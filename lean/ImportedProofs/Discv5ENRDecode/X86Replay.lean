import ImportedProofs.Discv5ENRDecode.X86Program
import ImportedProofs.Discv5ENRDecode.X86Entry
import ImportedProofs.Discv5ENRDecode.X86Extra

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

private abbrev scalarFamily := Discv5.Imported.Secp256k1Verify.X86_64.family 0

def family (base : Val) (layout : LinkLayout) : Family (Option Extra) where
  bytes _ := chunks layout
  address _ := base
  decoder _ := decodeChunk
  form
    | none => scalarFamily.form .verify
    | some e => fun i => i = e.instr
  observes
    | none => scalarFamily.observes .verify
    | some e => fun s _ => some (e.data s)
  observes_overlay := by
    rintro (_ | e) s m i
    · exact scalarFamily.observes_overlay .verify s m i
    · cases e <;> rfl
  memory_effect := by
    rintro (_ | e) i form
    · exact scalarFamily.memory_effect (r := .verify) form
    · change i = e.instr at form
      subst i
      intro s m d live seen reads
      change some (e.data s) = some d at seen
      obtain rfl := Option.some.inj seen
      obtain ⟨memory, overlay, _⟩ := e.effects s m live reads
      exact ⟨.none, fun _ h => h.elim, memory, overlay⟩
  platform := by
    rintro (_ | e) i form
    · exact scalarFamily.platform (r := .verify) form
    · change i = e.instr at form
      subst i
      intro s live
      exact (e.effects s s.mem live (fun _ _ => rfl)).2.2

theorem wrapper_step {base : Val} {layout : LinkLayout} {a : Authority} {s : Cpu} {op : Instr} {data}
    (live : s.ms = none)
    (found : Crypto.X86_64.FieldReplay.fetch decodeChunk (chunks layout) base s = some op)
    (form : (family base layout).form none op)
    (observed : (family base layout).observes none s op = some data)
    (permitted : PermittedAccesses a s op data) :
    LinkedReplay (family base layout) a s [(s.rip, op, data)] (X86.step op s) :=
  LinkedReplay.step (family := family base layout) (r := none) live found form observed permitted (.nil _)

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants execute_live_before)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Crypto.P256.PointLoad.X86_64 (scalar_access local_observations parentTrace)

def checkPath (layout : LinkLayout) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (lookup layout off = some i ∧ off + i.len ≤ 1178 ∧ off < 2 ^ 64) &&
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
    rw [← decode_eq] at parsed
    rw [← size_eq layout] at size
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
    have seen : (family base layout).observes none s op = some data :=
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

end Discv5.ENRDecode.X86_64
