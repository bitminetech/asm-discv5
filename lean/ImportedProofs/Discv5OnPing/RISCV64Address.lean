import ImportedProofs.Discv5OnPing.RISCV64Append

noncomputable section

namespace Discv5.OnPing.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

structure BytesArgs (p : Placement) (l : Layout) (r : Request) (s : Machine) : Prop extends AtChild l s where
  ptr : RLPBytes.RISCV64.pointer s = atField l (mid r).length
  src : RLPBytes.RISCV64.source s = sender l+16#64
  length : (RLPBytes.RISCV64.inputValue s).toNat = r.address.length
  data : Source (ramView p s) l r
  ptrReg : s.regs.get? .x10 = some (RLPBytes.RISCV64.pointer s)
  srcReg : s.regs.get? .x11 = some (RLPBytes.RISCV64.source s)
  sizeReg : s.regs.get? .x12 = some (RLPBytes.RISCV64.inputValue s)
  linkReg : s.regs.get? .x1 = some (RLPBytes.RISCV64.link s)

theorem BytesArgs.bytes (h : BytesArgs p l r s) :
    RLPBytes.RISCV64.dataBytes (ReqidOut.RISCV64.layout p) s = r.address := by
  rw [RLPBytes.RISCV64.dataBytes,h.src,h.length,bytes_view]
  exact h.data.ip

theorem BytesArgs.output (h : BytesArgs p l r s) :
    RLPBytes.RISCV64.output (ReqidOut.RISCV64.layout p) s = ⟨atField l (mid r).length,r.ipBytes.length⟩ := by
  rw [RLPBytes.RISCV64.output,RLPBytes.RISCV64.result,h.ptr,h.bytes]
  rfl

theorem BytesArgs.input (h : BytesArgs p l r s) :
    RLPBytes.RISCV64.input s = ⟨sender l+16#64,r.address.length⟩ := by
  rw [RLPBytes.RISCV64.input,h.src,h.length]

structure BytesMapping (p : Placement) (s : Machine) (pc : Address) (image : Address → Prop) : Prop where
  aligned : pc.toNat % 4 = 0
  valid : (RLPBytes.RISCV64.textRegion pc).Valid
  text : ∀ q, (RLPBytes.RISCV64.textRegion pc).Contains q → image q
  loaded : RLPBytes.RISCV64.CodeLoaded (ReqidOut.RISCV64.layout p) pc s
  back : (RLPBytes.RISCV64.link s).toNat % 2 = 0
  outside : ¬(RLPBytes.RISCV64.textRegion pc).Contains (RLPBytes.RISCV64.link s)
  resume : p.executable (RLPBytes.RISCV64.link s)
  platform : RLPBytes.RISCV64.LinuxBoundary (ReqidOut.RISCV64.layout p) s (RLPBytes.RISCV64.textRegion pc)
    (RLPBytes.RISCV64.input s) (RLPBytes.RISCV64.output (ReqidOut.RISCV64.layout p) s)

theorem bytes_entry (g : Space l i r code) (h : BytesArgs p l r s)
    (grant : Slice l code (mid r) r.ipBytes)
    (m : BytesMapping p s (childPC base .bytes) code)
    (pc : s.regs.get? .PC = some (childPC base .bytes)) :
    RLPBytes.RISCV64.Entry (ReqidOut.RISCV64.layout p) s (childPC base .bytes) := by
  refine ⟨pc,m.aligned,m.valid,?_,?_,?_,m.loaded,h.ptrReg,h.srcReg,h.sizeReg,⟨_,h.known,h.align g⟩,
    h.linkReg,m.back,m.outside,m.resume,m.platform⟩
  · rw [h.input]; exact (address_inside g.inner.valid r).1
  · rw [h.output]; exact grant.inside.1
  · rw [h.output]; exact grant.endOK

end Discv5.OnPing.RISCV64
