import ImportedProofs.Discv5OnPing.ARM64Append

namespace Discv5.OnPing.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

structure BytesArgs (l : Layout) (r : Request) (s : State) : Prop extends AtChild l s where
  ptr : s.readReg64 .x0 = atField l (mid r).length
  src : RLPBytes.ARM64.src s = sender l+16#64
  length : (RLPBytes.ARM64.length s).toNat = r.address.length
  data : Source s.mem l r

theorem BytesArgs.bytes (h : BytesArgs l r s) :
    RLPBytes.ARM64.dataBytes s = r.address := by
  rw [RLPBytes.ARM64.dataBytes,h.src,h.length]
  exact h.data.ip

theorem BytesArgs.output (h : BytesArgs l r s) :
    RLPBytes.ARM64.output s = ⟨atField l (mid r).length,r.ipBytes.length⟩ := by
  rw [RLPBytes.ARM64.output,RLPBytes.ARM64.result,RLPBytes.ARM64.dst,h.ptr,h.bytes]
  rfl

theorem BytesArgs.input (h : BytesArgs l r s) :
    RLPBytes.ARM64.input s = ⟨sender l+16#64,r.address.length⟩ := by
  rw [RLPBytes.ARM64.input,h.src,h.length]

structure BytesMapping (s : State) (image : Address → Prop) : Prop where
  loaded : RLPBytes.ARM64.ImageLoaded s.pc s.mem
  valid : (RLPBytes.ARM64.code s).Valid
  text : ∀ q, (RLPBytes.ARM64.code s).Contains q → image q
  read : ∀ j < (RLPBytes.ARM64.input s).size,
    s.mem.canRead ((RLPBytes.ARM64.input s).base + BitVec.ofNat 64 j) 1 = true
  write : ∀ j < (RLPBytes.ARM64.output s).size,
    s.mem.canWrite ((RLPBytes.ARM64.output s).base + BitVec.ofNat 64 j) 1 = true
  aligned : (RLPBytes.ARM64.continuation s).toNat % 4 = 0
  outside : ¬ (RLPBytes.ARM64.code s).Contains (RLPBytes.ARM64.continuation s)
  resume : s.mem.canExec (RLPBytes.ARM64.continuation s) 4 = true

theorem bytes_entry (g : Space l i r code) (h : BytesArgs l r s)
    (grant : Slice l code (mid r) r.ipBytes) (m : BytesMapping s code) :
    RLPBytes.ARM64.Entry s := by
  refine ⟨h.live,m.loaded,?_,?_,?_,m.valid,?_,?_,m.read,m.write,h.align g,m.aligned,m.outside,m.resume⟩
  · rw [h.input]; exact (address_inside g.inner.valid r).1
  · rw [h.output]; exact grant.inside.1
  · rw [h.output]; exact grant.endOK
  · rw [h.output]; exact grant.separate m.text
  · rw [h.input,h.output]
    exact fun _ hit out => grant.input (r := r) hit out

end Discv5.OnPing.ARM64
