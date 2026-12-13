import ImportedProofs.Secp256k1PublicKey.X86_64.Replay
import Proofs.P256PointLoad.X86Paths

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants execute_live_before localAccesses)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape wrapper_form)
open Crypto.P256.PointLoad.X86_64 (scalar_access)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

def checkFragment : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt off = some i ∧ off + i.len ≤ byteLength instructions ∧ off < 2 ^ 64) &&
      (wrapperShape i.op).isSome && (tail.isEmpty || Crypto.X86_64.linear i) && checkFragment (off + i.len) tail

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem wrapper_fragment_traced {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (checked : checkFragment off ops = true) (pc : s.rip = base + BitVec.ofNat 64 off)
    (image : loaded instructions base s) (code : CodeAuthority instructions base a)
    (grants : DataGrants a ops s) (live : (execute ops s).ms = none) :
    LinkedReplay (familyAt base) a s (publicEvents ops s) (execute ops s) ∧
      (publicEvents ops s).length = ops.length := by
  induction ops generalizing s off with
  | nil => exact ⟨.nil _, rfl⟩
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨parsed, size, fit⟩, supported⟩, linear⟩, rest⟩ := checked
    have form := wrapper_form supported
    obtain ⟨⟨data, observed, allowed⟩, remaining⟩ := grants
    have seen : wrapperObserves s i = some data := (scalar_access supported).trans observed
    have access : PermittedAccesses a s i data := by
      refine ⟨?_, allowed⟩
      rintro _ ⟨j, inside, rfl⟩
      change j < i.len at inside
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code.code _ (by omega)
    have running := execute_live_before (i :: tail) s live
    have fetch := fetch_loaded image pc fit parsed
    have first : LinkedReplay (familyAt base) a s [(s.rip, i, data)] (step i s) :=
      .step (r := Image.wrapper) running fetch (.scalar form) seen access (.nil _)
    change LinkedReplay (familyAt base) a s
      ((s.rip, i, (localAccesses s i).getD []) :: publicEvents tail (step i s)) (execute (i :: tail) s) ∧
        ((s.rip, i, (localAccesses s i).getD []) :: publicEvents tail (step i s)).length = (i :: tail).length
    rw [observed]
    cases tail with
    | nil => exact ⟨first, rfl⟩
    | cons op more =>
      have nextLive := execute_live_before (op :: more) (step i s) live
      have nextPC := form.next_pc running nextLive (by simpa using linear)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      obtain ⟨later, length⟩ := ih rest nextPC (first.keeps_code code image) remaining live
      exact ⟨first.append later, congrArg Nat.succ length⟩

theorem wrapper_fragment {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (checked : checkFragment off ops = true) (pc : s.rip = base + BitVec.ofNat 64 off)
    (image : loaded instructions base s) (code : CodeAuthority instructions base a)
    (grants : DataGrants a ops s) (live : (execute ops s).ms = none) :
    ∃ events, LinkedReplay (familyAt base) a s events (execute ops s) ∧ events.length = ops.length := by
  exact ⟨publicEvents ops s, wrapper_fragment_traced checked pc image code grants live⟩

end Discv5.Imported.Secp256k1PublicKey.X86_64
