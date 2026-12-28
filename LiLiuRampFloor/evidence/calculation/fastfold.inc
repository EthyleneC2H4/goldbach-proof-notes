// Sum two half-blocks in parallel. Each bit is 0 or 1. Up to 15 bytes
// can be added lane-wise without a carry between the two nibbles.
template<int J>
inline V sumRows(const u8* p,int d){
 if constexpr(J==1)return vld1q_u8(p);
 else return vaddq_u8(sumRows<J/2>(p,d),sumRows<J-J/2>(p+(J/2)*d,d));
}
inline void addSlice(u32*__restrict dest,const u16*__restrict v,int len){
 for(int j=0;j<len;++j)dest[j]+=v[j];
}
inline void rotatedAdd(u32*__restrict dest,const u16*__restrict v,int d,int offset){
 addSlice(dest+offset,v,d-offset);addSlice(dest,v+d-offset,offset);
}
static inline void separate(V s,u16 *lo,u16 *hi){
 V x=vandq_u8(s,vdupq_n_u8(15)),y=vshrq_n_u8(s,4);
 vst1q_u16(lo,vaddw_u8(vld1q_u16(lo),vget_low_u8(x)));
 vst1q_u16(lo+8,vaddw_high_u8(vld1q_u16(lo+8),x));
 vst1q_u16(hi,vaddw_u8(vld1q_u16(hi),vget_low_u8(y)));
 vst1q_u16(hi+8,vaddw_high_u8(vld1q_u16(hi+8),y));
}
template<int J>inline void tailRows(u8* __restrict dst,const u8* __restrict p,int d,int m){
 if(m>=J*d){
  for(int j=0;j<d;j+=16)vst1q_u8(dst+j,vaddq_u8(vld1q_u8(dst+j),sumRows<J>(p+j,d)));
  m-=J*d;p+=J*d;
 }
 if constexpr(J>1)tailRows<J/2>(dst,p,d,m);
 else for(int j=0;j<m;++j)dst[j]+=p[j];
}
template<int H=15>
inline void nibble(u32* __restrict out,const u8* __restrict f,int d,int m,int start){
 static_assert(H<=15);
 alignas(64) u16 lo[10032],hi[10032];alignas(64) u8 chunk[10032];
 int length=m;
 memset(lo,0,(d+16)*2);memset(hi,0,(d+16)*2);
 while(m>=H*d){
  for(int j=0;j<d;j+=16)separate(sumRows<H>(f+j,d),lo+j,hi+j);
  m-=H*d;f+=H*d;
 }
 if(m){
  memset(chunk,0,d+16);
  tailRows<8>(chunk,f,d,m);
  for(int j=0;j<d;j+=16)separate(vld1q_u8(chunk+j),lo+j,hi+j);
 }
 rotatedAdd(out,lo,d,start%d);rotatedAdd(out,hi,d,(start+length)%d);
}
