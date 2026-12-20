import ImportedProofs.Secp256k1Sign.RecordCodeX86_64
import ImportedProofs.Secp256k1Sign.ReplayX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.X86_64.Linked (LinkedReplay)

open Crypto.X86_64.Linked (Family)

private abbrev frameFamily := Crypto.P256.PointLoad.X86_64.family 0

def scaleSlot : Instr := ⟨.imulr .q .rcx (.reg .r12) (some 96),4⟩

theorem scale_platform (s : Cpu) (live : s.ms = none) :
    Crypto.X86_64.platformState (step scaleSlot s) = Crypto.X86_64.platformState s := by
  rw [scaleSlot, step_imulr .q .rcx (.reg .r12) (some 96) live (by decide) rfl]
  rfl

def family (base : Val) (layout : LinkLayout) : Family Unit where
  bytes _ := chunks layout
  address _ := base
  decoder _ := decodeChunk
  form _ i := frameFamily.form .parent i ∨ i = scaleSlot
  observes _ := frameFamily.observes .parent
  observes_overlay _ := frameFamily.observes_overlay .parent
  memory_effect := by
    intro _ _ form
    rcases form with scalar | rfl
    · exact frameFamily.memory_effect (r := .parent) scalar
    intro s m data live observed reads
    exact Crypto.Poly1305.X86_64.local_memory_effect scaleSlot s m data
      (.multiplyLow .rcx .r12 (some 96) 4 rfl) live observed reads
  platform := by
    intro _ _ form
    rcases form with scalar | rfl
    · exact frameFamily.platform (r := .parent) scalar
    exact scale_platform

theorem wrapper_step {base : Val} {layout : LinkLayout} {a : Authority} {s : Cpu} {op : Instr} {data}
    (live : s.ms = none)
    (found : Crypto.X86_64.FieldReplay.fetch decodeChunk (chunks layout) base s = some op)
    (form : (family base layout).form () op)
    (observed : (family base layout).observes () s op = some data)
    (permitted : PermittedAccesses a s op data) :
    LinkedReplay (family base layout) a s [(s.rip, op, data)] (X86.step op s) :=
  LinkedReplay.step (family := family base layout) (r := ()) live found form observed permitted (.nil _)

def branch (edge : Edge) (layout : LinkLayout) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (targetOffset layout edge - (Int.ofNat (site edge) + 5)))), 5⟩

def enter (edge : Edge) (layout : LinkLayout) (base : Val) (s : Cpu) : Cpu := {
  s with
  regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
  mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 ((site edge) + 5))
  rip := base + BitVec.ofInt 64 (targetOffset layout edge)
}

set_option maxRecDepth 60000 in
set_option maxHeartbeats 45000000 in
theorem checked (edge : Edge) (layout : LinkLayout) :
    decodeAt layout (site edge) = some (branch edge layout) ∧
      (site edge) + 5 ≤ byteLength (chunks layout) ∧ (site edge) < 2 ^ 64 := by
  cases edge <;> cases layout <;> decide +kernel

theorem enter_effect (edge : Edge) (layout : LinkLayout) (base : Val) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (site edge))
    (canonicalEntry : canonical (base + BitVec.ofInt 64 (targetOffset layout edge)) = true) :
    step (branch edge layout) s = enter edge layout base s := by
  let disp := BitVec.ofInt 64 (targetOffset layout edge - (Int.ofNat (site edge) + 5))
  have target : s.rip + 5#64 + disp = base + BitVec.ofInt 64 (targetOffset layout edge) := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    cases edge <;> cases layout <;> rfl
  rw [branch, step_call_rel disp live (target.symm ▸ canonicalEntry), target, pc, enter,
    BitVec.ofNat_add, BitVec.add_assoc]
  rfl

theorem replay (edge : Edge) {base : Val} {layout : LinkLayout} {s : Cpu} {a : Authority}
    (pc : s.rip = base + BitVec.ofNat 64 (site edge)) (live : s.ms = none)
    (image : loaded (chunks layout) base s) (code : CodeAuthority (chunks layout) base a)
    (grant : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ a.writable p)
    (canonicalEntry : canonical (base + BitVec.ofInt 64 (targetOffset layout edge)) = true) :
    LinkedReplay (family base layout) a s
      [(s.rip, branch edge layout, [⟨true, s.regs.get .rsp - 8#64, 8⟩])] (enter edge layout base s) := by
  obtain ⟨decoded, size, fit⟩ := checked edge layout
  have allowed : PermittedAccesses a s (branch edge layout) [⟨true, s.regs.get .rsp - 8#64, 8⟩] := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, within, rfl⟩
      change i < 5 at within
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code.code _ (by omega)
    · intro access hit p touched
      have eq := List.mem_singleton.mp hit
      subst access
      exact grant p touched
  rw [← enter_effect edge layout base s live pc canonicalEntry]
  exact wrapper_step (layout := layout) live (fetch_loaded image pc fit decoded) (.inl (.call _)) rfl allowed

end Discv5.RecordBuild.X86_64
