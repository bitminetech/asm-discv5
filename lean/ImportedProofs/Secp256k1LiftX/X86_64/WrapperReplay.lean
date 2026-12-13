import ImportedProofs.Secp256k1LiftX.X86_64.Children
import ImportedProofs.Secp256k1LiftX.X86_64.LocalWrites
import ImportedProofs.Secp256k1LiftX.X86_64.Parity
import ImportedProofs.Secp256k1LiftX.X86_64.Square

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants execute_live_before)
open Crypto.BlsFpNeg.X86_64 (LocalForm localAccesses local_memory_effect)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (scalar_access local_observations parentTrace)

def checkPath : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (Crypto.X86_64.FieldReplay.decodeAt decodeChunk instructions off = some i ∧ off + i.len ≤ byteLength instructions ∧ off < 2 ^ 64) &&
      (wrapperShape i.op).isSome && (tail.isEmpty || Crypto.X86_64.linear i) && checkPath (off + i.len) tail

private theorem keep_image {base : Val} {rights : Authority} {s : Cpu} {i : Instr} {data : List DataAccess}
    (image : loaded instructions base s) (code : CodeAuthority instructions base rights) (form : LocalForm i)
    (live : s.ms = none) (observed : localAccesses s i = some data) (access : PermittedAccesses rights s i data) :
    loaded instructions base (step i s) := by
  obtain ⟨effect, touched, memory, _⟩ := local_memory_effect i s s.mem data form live observed (fun _ _ => rfl)
  intro j inside
  let p := base + BitVec.ofNat 64 j
  have outside : ¬effect.touches p := by
    intro hit
    obtain ⟨a, recorded, writes, stored⟩ := touched p hit
    have allowed := (access.2 a recorded p stored).2
    exact code.separate p (code.code j inside).2 (by simpa [writes] using allowed)
  change UInt8.ofBitVec ((step i s).mem.read p) = _
  rw [memory, effect.frame _ _ outside]
  exact image j inside

theorem path_replay_exact {base : Val} {rights : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (check : checkPath off ops = true) (pc : s.rip = base + BitVec.ofNat 64 off)
    (image : loaded instructions base s) (entry : CodeAuthority instructions base rights)
    (grants : DataGrants rights ops s) (done : (execute ops s).ms = none) :
    LinkedReplay (family base) rights s (parentTrace ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [checkPath, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨⟨⟨parsed, size, fit⟩, supported⟩, linear⟩, rest⟩ := check
    have form := Crypto.Kzg.FrFromBytes.X86_64.wrapper_form supported
    obtain ⟨⟨data, observed, allowed⟩, remaining⟩ := grants
    have observedHere := (scalar_access supported).trans observed
    have access : PermittedAccesses rights s i data := by
      refine ⟨?_, allowed⟩
      rintro _ ⟨j, inside, rfl⟩
      change j < i.len at inside
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.code _ (by omega)
    have live := execute_live_before (i :: tail) s done
    have fetch : Crypto.X86_64.FieldReplay.fetch ((family base).decoder .lift) ((family base).bytes .lift)
        ((family base).address .lift) s = some i := by
      have same : (family base).address .lift = base := by
        change base + 0#64 = base
        exact BitVec.add_zero _
      rw [same]
      exact fetch_loaded image pc fit parsed
    have recorded : (family base).observes .lift s i = some data :=
      (local_observations form _).trans observedHere
    have eventSeen : Crypto.P256.PointLoad.X86_64.Image.parent.observes s i = some data := recorded
    rw [parentTrace, eventSeen, Option.getD_some]
    cases tail with
    | nil =>
      exact LinkedReplay.step (family := family base) (r := .lift) live fetch (.parent form) recorded access (.nil _)
    | cons op restOps =>
      have nextLive := execute_live_before (op :: restOps) (step i s) done
      have nextPC := form.next_pc live nextLive (by simpa using linear)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      have still := keep_image image entry form live observedHere access
      exact LinkedReplay.step (family := family base) (r := .lift) live fetch (.parent form)
        recorded access (ih rest nextPC still remaining done)

theorem path_replay {base : Val} {rights : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (check : checkPath off ops = true) (pc : s.rip = base + BitVec.ofNat 64 off)
    (image : loaded instructions base s) (entry : CodeAuthority instructions base rights)
    (grants : DataGrants rights ops s) (done : (execute ops s).ms = none) :
    ∃ events, LinkedReplay (family base) rights s events (execute ops s) :=
  ⟨_, path_replay_exact check pc image entry grants done⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem wrapper_checks :
    checkPath 0 enterCode = true ∧ checkPath 0x23 tagCode = true ∧
      checkPath 0x36 coordinateCode = true ∧ checkPath 0x78 storeInput = true ∧
      checkPath 0x10f squareCode = true ∧ checkPath 0x14b storeOne = true ∧
      checkPath 0x195 parityCode = true ∧ checkPath 0x1a1 storeZero = true ∧
      checkPath 0x1eb publish = true ∧ checkPath 0x234 leaveCode = true := by
  decide +kernel

set_option maxRecDepth 12000 in
theorem call_prepare_checked (site : CallSite) : checkPath site.startOffset site.prepare = true := by
  cases site <;> decide +kernel

end Discv5.Imported.Secp256k1LiftX.X86_64
