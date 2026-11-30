"""Exact algebraic certificate for the modified PW construction.
Requires numpy and sympy. All curvature computations in QQ(x), x=tan(delta/2).
Spatial jets are truncated at degree 2. The factor 4 converts from the
coordinate basis to (K_b,-J_b). The minimization uses four plane variables.
This verifies the finite algebraic calculations, not the geometric lemmas.
"""
# exact spatial and formal s Taylor curvature computation in rational function field.
import sympy as S
from sympy.polys.fields import field
from itertools import product
import numpy as np
import time
F,x=field('x',S.QQ)
t=F(1)
zero=F.zero;one=F.one
N=4
idx=[(0,0,0,0)]+[tuple(int(i==k) for i in range(N)) for k in range(N)]+[tuple(int(i==k)+int(i==l) for i in range(N)) for k in range(N) for l in range(k,N)]
ix={a:k for k,a in enumerate(idx)}
pairs=[(i,k,ix[tuple(a+b for a,b in zip(x,y))]) for i,x in enumerate(idx) for k,y in enumerate(idx) if sum(x)+sum(y)<=2]
class J:
 def __init__(self,v):self.v=v if isinstance(v,list) and len(v)==15 else [F(v)]+[zero]*14
 def __add__(self,b):return J([a+c for a,c in zip(self.v,jj(b).v)])
 __radd__=__add__
 def __neg__(self):return J([-a for a in self.v])
 def __sub__(self,b):return self+-jj(b)
 def __rsub__(self,b):return jj(b)+-self
 def __mul__(self,b):
  b=jj(b);out=[zero]*15
  for i,k,l in pairs:
   if self.v[i] and b.v[k]:out[l]+=self.v[i]*b.v[k]
  return J(out)
 __rmul__=__mul__
 def __truediv__(self,b):return self*jj(b)**-1
 def __rtruediv__(self,b):return jj(b)*self**-1
 def __pow__(self,k):
  if k==0:return J(one)
  if k==1:return self
  if k==2:return self*self
  if k==3:return self*self*self
  # v0 = 1 for square roots
  v=self.v[0];a=self-v
  if k==-1:return J(1/v)-a*(1/v**2)+a*a*(1/v**3)
  if v!=one:raise ValueError('sqrt base not one')
  return J(one)+a*k+a*a*k*(k-1)/2
 def __repr__(self):return 'J('+str(self.v[0])+')'
def jj(v):return v if isinstance(v,J) else J(v)
def matzero(n,m):return np.array([[zero for _ in range(m)] for _ in range(n)],dtype=object)
def inv(A):
 n=len(A);A=np.column_stack((A.copy(),np.eye(n,dtype=object)))
 for i in range(n):
  k=next(k for k in range(i,n) if bool(A[k,i].v[0] if isinstance(A[k,i],J) else A[k,i]));A[[i,k]]=A[[k,i]]
  d=A[i,i];A[i]=[v/d for v in A[i]]
  for k in range(n):
   if k!=i:
    d=A[k,i];A[k]=[a-d*b for a,b in zip(A[k],A[i])]
 return A[:,n:]
def dot(a,b):return sum(u*v for u,v in zip(a,b))
def cross(a,b):return np.array([a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]],dtype=object)
def sy(a,b):return (np.outer(a,b)+np.outer(b,a))/2

def data(phase,kind):
 # p1=(1,0,0), p2=(cos delta,sin delta,0), delta=2 arctan(x). external w=e_x or e_y. axes for a,b parallel b=e_z
 cp=(1-x*x)/(1+x*x);sp=2*x/(1+x*x);p0s=[[one,zero,zero],[cp,sp,zero]];bvec=[zero,zero,one];p=[];dp=[]
 for i,p0 in enumerate(p0s):
  a=cross(bvec,p0);b=bvec;xx=J([zero]+[one if k==2*i else zero for k in range(4)]+[zero]*10);yy=J([zero]+[one if k==2*i+1 else zero for k in range(4)]+[zero]*10);u=np.array([xx*a[k]+yy*b[k]+p0[k] for k in range(3)],dtype=object);r=(1+xx*xx+yy*yy)**S.Rational(-1,2)
  p.append(np.array([r*k for k in u],dtype=object));dp.append(np.array([[r*a[k]-u[k]*xx*r**3,r*b[k]-u[k]*yy*r**3] for k in range(3)],dtype=object))
 print("built coordinates",flush=True);G=matzero(4,4);P=matzero(3,4)
 for i in range(2):
  G[2*i:2*i+2,2*i:2*i+2]=dp[i].T@dp[i]
  for k in range(2):P[:,2*i+k]=cross(p[i],dp[i][:,k])
 print("built G P",flush=True);invG=inv(G);print("invG",flush=True);g=(G-P.T@inv(np.eye(3,dtype=object)*(1/t)+P@invG@P.T)@P)/2
 print("built g",flush=True)
 def forms(w):
  cv=np.concatenate([dp[i].T@cross(w,p[i]) for i in range(2)]);K=g@invG@cv;Jv=g@invG@(cv*np.array([1,1,-1,-1]));return K,Jv,(K-Jv)/2
 Kz,Jz,Vz=forms(bvec);print("forms Kz",flush=True);w=[[one,zero,zero],[zero,one,zero]][phase];Kw,Jw,Vw=forms(w)
 if kind in ['a','b']:
  Kp,Jp,Vp=forms(p[0]+p[1]);Km,Jm,Vm=forms(p[1]-p[0]);k1=sy(Vp,3*Kz+S.Rational(69,20)*Jz) if kind=='a' else 5*sy(Kp+Km,Vz)-sy(Vp,S.Rational(7,4)*Kz+S.Rational(11,4)*Jz)*dot(p[0],p[1]);c=0
 else:
  c=int(kind=='cd');k1=sy(Kw,Vz)+c*sy(Kz,Kz)
 k2=sy(Kz,Kz)*dot(Kz,inv(g)@Kz) if c else matzero(4,4)
 if kind=='cd':
  ig=inv(g);k2=k2+sy(Vz,Vz)*(dot(Kw,ig@Kw)/4)+sy(Kz,Vz)*dot(Kz,ig@Kw)
 base=G[:2,:2]/(2*(1+t));w=cross(bvec,p[0]);form=dp[0].T@w/(2*(1+t));norm=dot(w,w)/(2*(1+t));return g,k1,k2,base,sy(form,form),norm,c
def coefficients(d,nmax=2):
 g,k1,k2,base,ff,n,c=d
 cs=[a[2:,2:] for a in [g,k1,k2,matzero(4,4)]];bs=[a[:2,2:] for a in [g,k1,k2,matzero(4,4)]]
 ci=[inv(cs[0])]
 for r in range(1,nmax+1):ci.append(-ci[0]@sum(cs[i]@ci[r-i] for i in range(1,r+1)))
 gs=[]
 for r in range(nmax+1):
  a=sum(bs[i]@ci[j]@bs[r-i-j].T for i in range(r+1) for j in range(r-i+1))
  a=a+[base,c*ff,c*c*ff*n,matzero(2,2)][r]
  gs.append(np.block([[a,bs[r]],[bs[r].T,cs[r]]]))
 print('metric coefficients',flush=True)
 g0=[];G=[];dd=[];iv=[]
 for gg in gs:
  vs=np.array([[jj(gg[i,k]).v for k in range(4)] for i in range(4)],dtype=object)
  g0.append(vs[:,:,0]);dg=vs[:,:,1:5];ddg=np.empty((4,4,4,4),dtype=object)
  for a,b in product(range(4),repeat=2):ddg[:,:,a,b]=(1+(a==b))*vs[:,:,ix[tuple(int(l==a)+int(l==b) for l in range(4))]]
  G.append((dg.transpose(2,0,1)+dg.transpose(0,2,1)-dg)/2)
  dd.append((ddg.transpose(0,2,3,1)+ddg.transpose(2,0,1,3)-ddg.transpose(0,2,1,3)-ddg.transpose(2,0,3,1))/2)
 iv=[inv(g0[0])]
 for r in range(1,nmax+1):iv.append(-iv[0]@sum(g0[i]@iv[r-i] for i in range(1,r+1)))
 print('inverse coefficients',flush=True)
 def R(n,i,j,k,l):
  out=dd[n][i,j,k,l]
  for p in range(n+1):
   for q in range(n-p+1):
    r=n-p-q
    out+=dot(G[p][i,l],iv[r]@G[q][j,k])-dot(G[p][i,k],iv[r]@G[q][j,l])
  return out
 return R

def reduced(d):
 r=coefficients(d);ij=[(1,2),(3,2),(0,1),(0,3)];M=np.array([[r(0,i,j,k,l) for k,l in ij] for i,j in ij],dtype=object);q=r(0,0,2,1,3);M[0,3]+=q;M[3,0]+=q;M[1,2]-=q;M[2,1]-=q
 ell=np.array([2*r(1,0,2,i,j) for i,j in ij],dtype=object);raw=r(2,0,2,0,2)
 assert r(1,0,2,0,2)==zero
 res=4*raw-dot(ell,inv(M)@ell)
 return res
def reduced3(d):
 r=coefficients(d,3);ij=[(1,2),(3,2),(0,1),(0,3)];M=np.array([[r(0,i,j,k,l) for k,l in ij] for i,j in ij],dtype=object);q=r(0,0,2,1,3);M[0,3]+=q;M[3,0]+=q;M[1,2]-=q;M[2,1]-=q
 ell=np.array([2*r(1,0,2,i,j) for i,j in ij],dtype=object);w=-(inv(M)@ell)/2
 assert r(1,0,2,0,2)==zero
 assert 4*r(2,0,2,0,2)-dot(ell,inv(M)@ell)==zero
 W=[{(0,2):one},dict(zip(ij,w)),{(1,3):w[0]*w[3]-w[1]*w[2]}]
 res=zero
 for a in range(3):
  for b in range(min(2,3-a)+1):
   for (i,j),u in W[a].items():
    for (k,l),v in W[b].items():
     if u and v:res+=4*u*v*r(3-a-b,i,j,k,l)
 return res

if __name__=='__main__':
 z=S.Symbol('z'); X=S.Symbol('x')
 fa=(9*z**5-14380*z**4-274890*z**3-2063736*z**2+18552897*z-2808540)/(25600*(z+3)**3*(z+15))
 fb=(-225*z**6+4863*z**5-173431*z**4-1822014*z**3-5546259*z**2+1674567*z+1979235)/(2304*(z+3)**3*(z+15))
 for kind,f in [('a',fa),('b',fb)]:
  result=reduced(data(0,kind))
  assert S.cancel(result.as_expr()-f.subs(z,4*X**2/(1+X**2)**2))==0
  print('Verified rational function for channel',kind,flush=True)
 a=S.Symbol('a',positive=True)
 def mean_inv(A,k):
  return ((-1)**(k-1)*S.diff(1/S.sqrt(a*(a+1)),a,k-1)/S.factorial(k-1)).subs(a,A)
 m3=[mean_inv(3,k) for k in (1,2,3)]; m15=mean_inv(15,1)
 A=S.Rational(9,51200)-S.Rational(3649,6400)+S.Rational(15987,1280)*m15-S.Rational(30723,3200)*m3[0]+S.Rational(645183,6400)*m3[1]-S.Rational(92169,400)*m3[2]
 B=-S.Rational(25,256)*S.Rational(3,8)+S.Rational(3421,768)/2-S.Rational(383293,2304)+S.Rational(489845,192)*m15-S.Rational(231,8)*m3[0]+S.Rational(4851,16)*m3[1]-693*m3[2]
 assert S.simplify(A-(10658*S.sqrt(15)-29183)/51200)==0
 assert S.simplify(B-(783752*S.sqrt(15)-3025967)/18432)==0
 assert 15*10658**2>29183**2 and 15*783752**2>3025967**2
 print('Verified exact positive means',S.simplify(A),S.simplify(B),flush=True)
 for phase in (0,1):
  result=reduced3(data(phase,'cd'))
  assert result==F(S.Rational(1,144))
  print('Verified zero second coefficient and cubic coefficient 1/144, phase',phase,flush=True)
 print('All exact algebraic checks passed.',flush=True)
