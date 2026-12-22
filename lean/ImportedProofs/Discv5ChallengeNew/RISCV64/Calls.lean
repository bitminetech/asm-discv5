import ImportedProofs.Discv5ChallengeNew.RISCV64.InstructionFetch
import ImportedProofs.Discv5RandomRISCV64.VirtualCall

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64
  (TranslatedMemory VirtualState UserDecodeProfile FetchAuthority WrapperFetchPermission NativeEffects)

set_option maxRecDepth 1000000
set_option maxHeartbeats 12000000

def wrappedAddress : LinkedImage → Word
  | .runner => 0x47510
  | .node => 0x432d0

def edge (i : Fin 8) : Site := edges[i.val]'(by exact i.isLt)

def delta (i : Fin 8) : BitVec 21 :=
  match (edge i).instr with
  | .JAL (imm, _) => imm
  | _ => 0

def destination (base : Word) (i : Fin 8) : Word :=
  if i.val = 2 ∨ i.val = 5 then randomBase base
  else if i.val = 6 then nodeFindBase base
  else if i.val = 7 then storeBase base else copyBase base

def callPC (linked : LinkedImage) (i : Fin 8) : Word :=
  wrappedAddress linked + BitVec.ofNat 64 (edge i).offset

def resumePC (linked : LinkedImage) (i : Fin 8) : Word := callPC linked i + 4#64

theorem member (i : Fin 8) : edge i ∈ sites := by
  obtain ⟨n, bound⟩ := i
  have alternatives : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases alternatives with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp [edge, edges, sites]

private theorem edge_form (i : Fin 8) :
    (edge i).instr = .JAL (delta i, .Regidx 1) := by
  obtain ⟨n, bound⟩ := i
  have alternatives : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases alternatives with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

private theorem edge_width : ∀ i : Fin 8, (edge i).encoding.width = 4 := by decide +kernel

private theorem runner_destination : ∀ i : Fin 8,
    callPC .runner i + (delta i).signExtend 64 = destination (wrappedAddress .runner) i := by
  decide +kernel

private theorem node_destination : ∀ i : Fin 8,
    callPC .node i + (delta i).signExtend 64 = destination (wrappedAddress .node) i := by
  decide +kernel

private theorem runner_even : ∀ i : Fin 8,
    Sail.BitVec.access (destination (wrappedAddress .runner) i) 0 = 0#1 := by decide +kernel

private theorem node_even : ∀ i : Fin 8,
    Sail.BitVec.access (destination (wrappedAddress .node) i) 0 = 0#1 := by decide +kernel

theorem serialized_link (linked : LinkedImage) (i : Fin 8) :
    (edge i).instr = .JAL (delta i, .Regidx 1) ∧
    (edge i).encoding.width = 4 ∧
    callPC linked i + (delta i).signExtend 64 = destination (wrappedAddress linked) i ∧
    Sail.BitVec.access (destination (wrappedAddress linked) i) 0 = 0#1 := by
  refine ⟨edge_form i, edge_width i, ?_⟩
  cases linked
  · exact ⟨runner_destination i, runner_even i⟩
  · exact ⟨node_destination i, node_even i⟩

def enteredState (linked : LinkedImage) (i : Fin 8) (s : CPU) : CPU :=
  { (s.put 1 (resumePC linked i)) with pc := destination (wrappedAddress linked) i }

theorem enter_actual_child {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (linked : LinkedImage) (i : Fin 8) (atSite : s.pc = callPC linked i)
    (loaded : WrapperLoaded (wrappedAddress linked) s.mem) (view : VirtualState layout m s)
    (profile : UserDecodeProfile m) (authority : FetchAuthority layout m s)
    (executable : WrapperFetchPermission s) (even : s.pc.toNat % 2 = 0) :
    ∃ out, stepScalar.run m = .ok (some (edge i).instr) out ∧
      VirtualState layout out (enteredState linked i s) ∧
      SystemRegistersAgree m out ∧ out.mem = m.mem ∧ RAMFrame layout.owned m out ∧ NativeEffects m out := by
  obtain ⟨form, width, dest, evenDest⟩ := serialized_link linked i
  have inImage := member i
  have word := fetchWord inImage loaded
  change instructionBits s.mem (callPC linked i) = _ at word
  rw [← atSite] at word
  have compressed := run_currentlyEnabled_zca m profile.misa
  have fetched := Discv5.Reseed.RISCV64.fetchWrapper view profile authority even executable
  have parsed : decodeFetched m (instructionBits s.mem s.pc) =
      some (4, .ok (.JAL (delta i, .Regidx 1)) m) := by
    rw [word]
    have fromImage := decoded m compressed profile.landing inImage
    cases shape : (edge i).encoding with
    | compressed low => simp [shape, Encoding.width] at width
    | base full =>
      simpa [shape, Encoding.width, Encoding.decode, decodeFetched, form] using fromImage
  have target : s.pc + (delta i).signExtend 64 = destination (wrappedAddress linked) i := atSite ▸ dest
  have aligned := target.symm ▸ evenDest
  have link : (s.advance 4).pc = resumePC linked i := by
    change s.pc + 4#64 = _
    rw [atSite]
    rfl
  obtain ⟨out, retired, regs, mem, stable, effects⟩ :=
    Discv5.Reseed.RISCV64.retireDirectCall m s view.regs (delta i) _ profile.misa (by decide) aligned
  rw [link, target] at regs
  refine ⟨out, ?_, ⟨?_, ?_⟩, stable, mem, RAMFrame.same mem, effects⟩
  · rw [form]
    exact stepScalar_of_fetch fetched parsed compressed retired
  · exact ⟨regs.pc, regs.gprs⟩
  · intro a seen
    rw [mem]
    exact view.ram a seen

end Discv5.ChallengeNew.RISCV64
