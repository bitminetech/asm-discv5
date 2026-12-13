import ImportedProofs.Secp256k1Verify.X86_64.Replay

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event MemoryEffect platformState)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.Keccak256 (byteLength)

inductive FullRoutine
  | basic (part : Routine)
  | flags

inductive RegisterFlags : Instr → Prop
  | move (dst src : GPR) (n : Nat) : RegisterFlags ⟨.cmov .ae .q dst (.reg src), n⟩
  | bit (dst : GPR) : RegisterFlags ⟨.setcc .e (.reg dst), 4⟩

private theorem flag_mem {i : Instr} (f : RegisterFlags i) (s : Cpu) (m : Mem) (live : s.ms = none) :
    (step i s).mem = s.mem ∧ step i {s with mem := m} = {step i s with mem := m} := by
  cases f with
  | bit dst =>
    rw [step_setcc_reg .e dst live, step_setcc_reg .e dst (by exact live)]
    exact ⟨rfl, rfl⟩
  | move dst src n =>
    simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Cc.eval,
      Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip]

private theorem flag_platform {i : Instr} (f : RegisterFlags i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases f with
  | bit dst => rw [step_setcc_reg .e dst live]; rfl
  | move dst src n =>
    simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Cc.eval, Cpu.readOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setRip, platformState]

def fullFamily (base : Val) : Family FullRoutine where
  bytes
    | .basic r => (family base).bytes r
    | .flags => instructions
  address
    | .basic r => (family base).address r
    | .flags => base
  decoder
    | .basic r => (family base).decoder r
    | .flags => decodeChunk
  form
    | .basic r => (family base).form r
    | .flags => RegisterFlags
  observes
    | .basic r => (family base).observes r
    | .flags => fun _ _ => some []
  observes_overlay := by
    intro r s m i
    cases r with
    | basic part => exact (family base).observes_overlay part s m i
    | flags => rfl
  memory_effect := by
    intro r i kind s m data live seen agree
    cases r with
    | basic part => exact (family base).memory_effect (r := part) kind s m data live seen agree
    | flags =>
      obtain ⟨original, overlay⟩ := flag_mem kind s m live
      exact ⟨.none, fun _ h => h.elim, original, overlay⟩
  platform := by
    intro r i kind s live
    cases r with
    | basic part => exact (family base).platform (r := part) kind s live
    | flags => exact flag_platform kind s live

theorem widen_replay {base : Val} {a : Authority} {s t : Cpu} {events : List Event}
    (replay : LinkedReplay (family base) a s events t) : LinkedReplay (fullFamily base) a s events t := by
  induction replay with
  | nil => exact .nil _
  | @step _ _ r _ _ _ live found form seen grants tail ih =>
    exact LinkedReplay.step (family := fullFamily base) (r := .basic r) live found form seen grants ih

theorem flag_advance {i : Instr} (f : RegisterFlags i) (s : Cpu) (live : s.ms = none) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len ∧ (step i s).ms = none := by
  cases f with
  | bit dst => rw [step_setcc_reg .e dst live]; exact ⟨rfl, live⟩
  | move dst src n =>
    simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Cc.eval, Cpu.readOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setRip]

def checkFlagPath : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt off = some i ∧ off + i.len ≤ byteLength instructions ∧ off < 2^64) &&
      checkFlagPath (off + i.len) tail

def flagEvents : List Instr → Cpu → List Event
  | [], _ => []
  | op :: tail, s => (s.rip, op, []) :: flagEvents tail (step op s)

theorem flag_path_replay {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (checked : checkFlagPath off ops = true) (forms : ∀ i ∈ ops, RegisterFlags i)
    (pc : s.rip = base + BitVec.ofNat 64 off) (live : s.ms = none)
    (image : loaded instructions base s) (rights : CodeAuthority instructions base a) :
    LinkedReplay (fullFamily base) a s (flagEvents ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons op tail ih =>
    simp only [checkFlagPath, decide_eq_true_eq, Bool.and_eq_true] at checked
    obtain ⟨⟨parsed, size, fit⟩, remaining⟩ := checked
    have shape := forms op (by simp)
    have head := LinkedReplay.step (family := fullFamily base) (r := .flags) (i := op) (data := [])
      live (fetch_loaded image pc fit parsed) shape rfl
      ⟨by
        rintro _ ⟨j, inside, rfl⟩
        change j < op.len at inside
        rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact rights.code _ (by omega), by simp⟩ (LinkedReplay.nil _)
    have code := head.keeps_code ⟨rights.code, rights.separate⟩ image
    obtain ⟨next, still⟩ := flag_advance shape s live
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at next
    exact head.append (ih remaining (fun i hi => forms i (List.mem_cons_of_mem _ hi)) next still code)

end Discv5.Imported.Secp256k1Verify.X86_64
