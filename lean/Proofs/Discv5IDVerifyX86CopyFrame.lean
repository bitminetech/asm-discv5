import Proofs.Discv5IDVerifyX86CopySequence

namespace Discv5.IDVerify.X86_64

open X86
open AES128GHASH.RV64 (octets)
open Crypto.X86_64 (byteView byteView_read)
open Crypto.Baseline (Authority)
open Discv5.Bucket.X86_64 (writeN_outside)
open Discv5.Copy.X86_64 (Entry Completed)

theorem Piece.copy_frame (part : Piece) {layout : LinkLayout} {base : Val} {a : Authority}
    {initial out : Cpu} {trace}
    (admitted : Entry (copyGrants a) (part.edge.enter layout base initial))
    (run : Completed (part.edge.enter layout base initial) out trace)
    (p : Val)
    (offDst : ¬(Discv5.Copy.X86_64.destination (part.edge.enter layout base initial)).Contains p)
    (offSpill : ∀ i < 8, p ≠ initial.regs.get .rsp - 8#64 + BitVec.ofNat 64 i) :
    out.mem.read p = initial.mem.read p := by
  let child := part.edge.enter layout base initial
  have frame := (_root_.X86_64.discv5_copy.equal.memorySafety (copyGrants a) child out trace admitted run).2
  have same : child.mem.read p = initial.mem.read p := by
    change (initial.mem.writeSize .q (initial.regs.get .rsp - 8#64) _).read p = _
    rw [Mem.writeSize, writeN_outside]
    exact offSpill
  exact (frame p offDst).trans same

theorem read8_to_octets {a b : Mem} {start : Val} {count : Nat}
    (bytes : ∀ i < count, a.read (start + BitVec.ofNat 64 i) = b.read (start + BitVec.ofNat 64 i)) :
    octets (byteView a) start count = octets (byteView b) start count := by
  simp only [octets, byteView_read]
  apply List.map_congr_left
  intro i member
  rw [bytes i (List.mem_range.mp member)]

end Discv5.IDVerify.X86_64
