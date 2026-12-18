import ImportedProofs.Secp256k1ECDH.RISCV64.MulStack
import ImportedProofs.Secp256k1ECDH.RISCV64.SavedFrame

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Secp256k1PointMul.RISCV64 (ValueAt)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000
attribute [local irreducible] liftState

def StackFrame (s t : CPU) : Prop :=
  ∀ p, ¬ (stack s).Contains p → t.mem.cells p = s.mem.cells p

theorem mul_frame {s u t : CPU} {events} (h : Entry s)
    (trace : ValidationTrace s u events) (state : Validated s u)
    (call : MulCall s.pc u t) : StackFrame s t := by
  intro p away
  have key := regionSlice_inside _ 992 32 h.stackRead.extent (by change _ ≤ 1392; decide)
  obtain ⟨v, _, _, ready, same⟩ := trace.peerFrame
  rw [prepare_outside h state call p (fun hit => away (key p hit)), same]
  exact ready.outside h p away

theorem StackFrame.value {s t : CPU} (frame : StackFrame s t) {region : Region}
    (valid : region.Valid) (away : (stack s).Disjoint region) (off : Nat)
    (fits : off + 32 ≤ region.bytes) :
    ValueAt t.mem (region.base + BitVec.ofNat 64 off) =
      ValueAt s.mem (region.base + BitVec.ofNat 64 off) := by
  have same p (hit : region.Contains p) := frame p (fun used => away p ⟨used, hit⟩)
  exact congrArg Crypto.P256.ModAdd.Words.value (read_limbs_on valid same off fits)

theorem StackFrame.word {s t : CPU} (frame : StackFrame s t) {region : Region}
    (valid : region.Valid) (away : (stack s).Disjoint region) (off : Nat)
    (fits : off + 8 ≤ region.bytes) :
    t.mem.read64 (region.base + BitVec.ofNat 64 off) =
      s.mem.read64 (region.base + BitVec.ofNat 64 off) := by
  have same p (hit : region.Contains p) := frame p (fun used => away p ⟨used, hit⟩)
  exact read_word_on valid same off fits

end Discv5.Imported.Secp256k1ECDH.RISCV64
