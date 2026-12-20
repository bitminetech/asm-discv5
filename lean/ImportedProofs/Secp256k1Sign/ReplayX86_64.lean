import ImportedProofs.Secp256k1Sign.SetupX86_64
import Proofs.Discv5IDVerifyX86CopyReplay

namespace Discv5.IDSign.X86_64
open Discv5.IDVerify.X86_64 (PayloadPart copySetup copy_setup_effect digestSetup digest_setup_effect)


open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

private abbrev scalarFamily := Discv5.Imported.Secp256k1Verify.X86_64.family 0

def family (base : Val) (layout : LinkLayout) : Family Unit where
  bytes _ := chunks layout
  address _ := base
  decoder _ := decodeChunk
  form _ := scalarFamily.form .verify
  observes _ := scalarFamily.observes .verify
  observes_overlay _ := scalarFamily.observes_overlay .verify
  memory_effect := by
    intro _ _ form
    exact scalarFamily.memory_effect (r := .verify) form
  platform := by
    intro _ _ form
    exact scalarFamily.platform (r := .verify) form

theorem wrapper_step {base : Val} {layout : LinkLayout} {a : Authority} {s : Cpu} {op : Instr} {data}
    (live : s.ms = none)
    (found : Crypto.X86_64.FieldReplay.fetch decodeChunk (chunks layout) base s = some op)
    (form : (family base layout).form () op)
    (observed : (family base layout).observes () s op = some data)
    (permitted : PermittedAccesses a s op data) :
    LinkedReplay (family base layout) a s [(s.rip, op, data)] (X86.step op s) :=
  LinkedReplay.step (family := family base layout) (r := ()) live found form observed permitted (.nil _)

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants execute_live_before)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Crypto.P256.PointLoad.X86_64 (scalar_access local_observations parentTrace)

def checkPath (layout : LinkLayout) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt layout off = some i ∧ off + i.len ≤ byteLength (chunks layout) ∧ off < 2 ^ 64) &&
      (wrapperShape i.op).isSome && (tail.isEmpty || Crypto.X86_64.linear i) && checkPath layout (off + i.len) tail

theorem path_replay {base : Val} {layout : LinkLayout} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (checked : checkPath layout off ops = true) (pc : s.rip = base + BitVec.ofNat 64 off)
    (image : loaded (chunks layout) base s) (rights : CodeAuthority (chunks layout) base a)
    (grants : DataGrants a ops s) (done : (execute ops s).ms = none) :
    LinkedReplay (family base layout) a s (parentTrace ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons op tail ih =>
    simp only [checkPath, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨parsed, size, fit⟩, supported⟩, linear⟩, rest⟩ := checked
    obtain ⟨⟨data, observed, allowed⟩, remaining⟩ := grants
    have form := Crypto.Kzg.FrFromBytes.X86_64.wrapper_form supported
    have permissions : PermittedAccesses a s op data := by
      refine ⟨?_, allowed⟩
      rintro _ ⟨j, inside, rfl⟩
      change j < op.len at inside
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact rights.code _ (by omega)
    have live := execute_live_before (op :: tail) s done
    have found := fetch_loaded image pc fit parsed
    have seen : (family base layout).observes () s op = some data :=
      (local_observations form _).trans ((scalar_access supported).trans observed)
    have head := wrapper_step (layout := layout) live found (.parent form) seen permissions
    have eventSeen : Crypto.P256.PointLoad.X86_64.Image.parent.observes s op = some data := seen
    rw [parentTrace, eventSeen, Option.getD_some]
    cases tail with
    | nil => exact head
    | cons i restOps =>
      have nextLive := execute_live_before (i :: restOps) (step op s) done
      have nextPC := form.next_pc live nextLive (by simpa using linear)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      have still := head.keeps_code ⟨rights.code, rights.separate⟩ image
      exact head.append (ih rest nextPC still remaining done)

theorem entry_supported (layout : LinkLayout) : checkPath layout 0 entry = true := by
  cases layout <;> decide +kernel

theorem copy_setup_supported (layout : LinkLayout) (part : PayloadPart) :
    checkPath layout (part.setupOffset - 7) (copySetup part) = true := by
  cases layout <;> cases part <;> decide +kernel

theorem digest_setup_supported (layout : LinkLayout) : checkPath layout 0x64 digestSetup = true := by
  cases layout <;> decide +kernel


theorem signer_setup_supported (layout : LinkLayout) : checkPath layout 0x7b setup = true := by
  cases layout <;> decide +kernel

end Discv5.IDSign.X86_64
