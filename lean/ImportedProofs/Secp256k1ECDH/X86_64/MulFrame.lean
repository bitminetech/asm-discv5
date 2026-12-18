import ImportedProofs.Secp256k1ECDH.X86_64.MulStack
import ImportedProofs.Secp256k1ECDH.X86_64.SavedFrame

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Secp256k1PointMul.X86_64 (ValueAt)
open Crypto.P256.ModPow.X86_64 (read_limbs_of_agreement read_word_of_agreement)

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000
attribute [local irreducible] liftState

def StackFrame (s t : Cpu) : Prop :=
  ∀ p, ¬ (stack s).Contains p → t.mem.read p = s.mem.read p

theorem mul_frame {s u t : Cpu} {a : Authority} {events} (h : Entry s a)
    (trace : ValidationTrace s a u events) (state : Validated s u)
    (call : MulCall s.rip u t) : StackFrame s t := by
  intro p away
  have key := regionSlice_inside _ 1112 32 h.stackRead.extent (by change _ ≤ 1264; decide)
  have slot := regionSlice_inside _ 912 8 h.stackRead.extent (by change _ ≤ 1264; decide)
  obtain ⟨v, ready, same⟩ := trace.peerFrame
  rw [prepare_outside h state call p (fun hit => away (key p hit)) (fun hit => away (slot p hit)), same]
  exact h.lift_return_outside ready p away

theorem StackFrame.value {s t : Cpu} (frame : StackFrame s t) {region : Region}
    (valid : region.Valid) (away : (stack s).Disjoint region) (off : Nat)
    (fits : off + 32 ≤ region.bytes) :
    ValueAt t.mem (region.base + BitVec.ofNat 64 off) =
      ValueAt s.mem (region.base + BitVec.ofNat 64 off) := by
  have same p (hit : region.Contains p) := frame p (fun used => away p ⟨used, hit⟩)
  rw [value_read, value_read]
  exact congrArg Crypto.P256.ModAdd.Words.value (read_limbs_of_agreement s.mem t.mem
    (regionSlice region off 32) (regionSlice_valid _ _ _ valid fits) (by change 32 ≤ 32; decide)
    (fun p hit => same p (regionSlice_inside _ _ _ valid fits p hit)))

theorem StackFrame.word {s t : Cpu} (frame : StackFrame s t) {region : Region}
    (valid : region.Valid) (away : (stack s).Disjoint region) (off : Nat)
    (fits : off + 8 ≤ region.bytes) :
    t.mem.readSize .q (region.base + BitVec.ofNat 64 off) =
      s.mem.readSize .q (region.base + BitVec.ofNat 64 off) := by
  have same p (hit : region.Contains p) := frame p (fun used => away p ⟨used, hit⟩)
  exact read_word_of_agreement s.mem t.mem region valid same off fits

end Discv5.Imported.Secp256k1ECDH.X86_64
