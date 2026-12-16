import ImportedProofs.Discv5OnPing.X86_64Append

namespace Discv5.OnPing.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

def bytesAuthority (a : MsgFinish.X86_64.Authority) : RLPBytes.X86_64.Authority :=
  ⟨a.readable,a.writable,a.executable⟩

structure BytesArgs (l : Layout) (r : Request) (s : Cpu) : Prop extends AtChild l s where
  ptr : s.regs.rdi = atField l (mid r).length
  src : RLPBytes.X86_64.src s = sender l+16#64
  length : (RLPBytes.X86_64.length s).toNat = r.address.length
  data : Source (byteView s.mem) l r

theorem BytesArgs.bytes (h : BytesArgs l r s) :
    RLPBytes.X86_64.dataBytes s = r.address := by
  rw [RLPBytes.X86_64.dataBytes,h.src,h.length,RLPBytes.X86_64.readBytes,Reply.X86_64.bytes_view]
  exact h.data.ip

theorem BytesArgs.output (h : BytesArgs l r s) :
    RLPBytes.X86_64.output s = ⟨atField l (mid r).length,r.ipBytes.length⟩ := by
  rw [RLPBytes.X86_64.output,RLPBytes.X86_64.result,h.ptr,h.bytes]
  rfl

theorem BytesArgs.input (h : BytesArgs l r s) :
    RLPBytes.X86_64.input s = ⟨sender l+16#64,r.address.length⟩ := by
  rw [RLPBytes.X86_64.input,h.src,h.length]

structure BytesMapping (auth : MsgFinish.X86_64.Authority) (s : Cpu) (image : Address → Prop) : Prop where
  loaded : RLPBytes.X86_64.ImageLoaded s.rip s.mem
  valid : (RLPBytes.X86_64.code s).Valid
  text : ∀ q, (RLPBytes.X86_64.code s).Contains q → image q
  back : canonical (s.regs.rsp + 8#64) = true
  canon : ∀ j < 109, canonical (s.rip + BitVec.ofNat 64 j) = true
  resume : canonical (RLPBytes.X86_64.continuation s) = true
  fetch : ∀ q, (RLPBytes.X86_64.code s).Contains q → auth.executable q
  write : ∀ q, (RLPBytes.X86_64.output s).Contains q → auth.writable q
  data : ∀ q, (RLPBytes.X86_64.input s).Contains q → auth.readable q
  read : ∀ q, (RLPBytes.X86_64.returnSlot s).Contains q → auth.readable q
  outside : ¬ (RLPBytes.X86_64.code s).Contains (RLPBytes.X86_64.continuation s)
  exec : auth.executable (RLPBytes.X86_64.continuation s)

theorem bytes_entry (g : Space l i r code) (h : BytesArgs l r s)
    (grant : Slice l code (mid r) r.ipBytes) (m : BytesMapping auth s code) :
    RLPBytes.X86_64.Entry (bytesAuthority auth) s := by
  refine ⟨h.live,m.loaded,m.valid,?_,?_,?_,h.slot g,?_,?_,?_,h.align g,h.direction,m.back,
    m.canon,m.resume,m.fetch,m.write,m.data,m.read,m.outside,m.exec⟩
  · rw [h.input]; exact (address_inside g.inner.valid r).1
  · rw [h.output]; exact grant.inside.1
  · rw [h.output]; exact grant.endOK
  · rw [h.output]; exact grant.separate m.text
  · rw [h.input,h.output]
    exact fun _ hit out => grant.input (r := r) hit out
  · rw [h.output,RLPBytes.X86_64.returnSlot,h.sp]
    intro q hit out
    exact grant.stack _ (.inl (return_in g h.arch hit)) out

end Discv5.OnPing.X86_64
