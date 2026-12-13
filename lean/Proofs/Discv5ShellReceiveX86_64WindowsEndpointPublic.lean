import Proofs.Discv5ShellReceiveX86_64WindowsClockPublic
import Proofs.Discv5ShellReceiveX86_64LinuxPublicChild

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellReceive.X86_64.Linux
  (erase eraseMemory erase_eq_nonmemory eraseMemory_read eraseMemory_readN ReadVisible erase_endpoint_instruction)
open Discv5.ShellEndpoint.X86_64
  (Completed memoryImage EventGranted inputRegion returnSlot continuation)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem visible_region {h : Val → Bool} {p : Val} {n : Nat}
    (visible : ∀ i < n, h (p + BitVec.ofNat 64 i) = false) :
    ∀ a, (⟨p,n⟩ : Region).Contains a → h a = false := by
  intro a inside
  change p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + n at inside
  have fit : (a-p).toNat < n := by rw [BitVec.toNat_sub_of_le inside.1]; omega
  have addr : a = p + BitVec.ofNat 64 (a-p).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [addr]
  exact visible _ fit

private theorem endpoint_mirror {h : Val → Bool} {g start s t u base stop trace}
    (code : ∀ i < (Discv5.ShellEndpoint.X86_64.image .windows).length,
      h (base + BitVec.ofNat 64 i) = false)
    (source : ∀ a, (inputRegion start).Contains a → h a = false)
    (ret : ∀ a, (returnSlot start).Contains a → h a = false)
    (run : Completed .windows base stop s trace t)
    (grants : ∀ e ∈ trace, EventGranted .windows g start e)
    (same : erase h s = erase h u) :
    ∃ v, Completed .windows base stop u trace v ∧ erase h t = erase h v := by
  induction run generalizing u with
  | returned atReturn =>
    exact ⟨u, .returned ((congrArg Cpu.rip same).symm.trans atReturn), same⟩
  | @next s final instr tail live away fetched suffix ih =>
    have front := grants (Discv5.ShellEndpoint.X86_64.observe s instr) (by simp)
    have rd : ReadVisible h (Discv5.ShellEndpoint.X86_64.observe s instr) := by
      intro p size reads i fit
      rcases (front.2.1 p size reads i fit).1 with src | link
      · exact source _ src
      · exact ret _ link
    have replace := erase_eq_nonmemory same
    have codeSame : memoryImage .windows base s.mem = memoryImage .windows base u.mem := by
      unfold memoryImage
      apply List.map_congr_left
      intro i fit
      have visible := code i (List.mem_range.mp fit)
      have mem := congrArg Cpu.mem same
      apply congrArg UInt8.ofBitVec
      exact (eraseMemory_read h s.mem _ visible).symm.trans
        ((congrArg (fun m : Mem => m.read (base + BitVec.ofNat 64 i)) mem).trans
          (eraseMemory_read h u.mem _ visible))
    have found : Discv5.ShellEndpoint.X86_64.fetch .windows base u = some instr := by
      have pcEq : s.rip = u.rip := (show (erase h s).rip = (erase h u).rip from congrArg Cpu.rip same)
      unfold Discv5.ShellEndpoint.X86_64.fetch at fetched ⊢
      rw [← pcEq, ← codeSame]
      exact fetched
    unfold Discv5.ShellEndpoint.X86_64.fetch at fetched
    dsimp only at fetched
    split at fetched
    · obtain ⟨obs, effect⟩ := erase_endpoint_instruction s instr h u.mem
        ((congrArg Cpu.mem same).symm) _ fetched live rd
      rw [← replace] at obs effect
      obtain ⟨v, next, related⟩ :=
        ih (fun e mem => grants e (List.mem_cons_of_mem _ mem)) effect.symm
      refine ⟨v, ?_, related⟩
      rw [← obs]
      exact .next (by rw [replace]; exact live) (by rw [replace]; exact away) found next
    · cases fetched

theorem child_return_read {g api table socket deadline owner} {s : Cpu}
    (entry : Entry g api table socket deadline owner) (sp : s.regs.rsp = localBase owner - 8) :
    Reads g owner s.regs.rsp 8 := by
  obtain ⟨valid, subset⟩ := input_region entry 48 8 (by decide) (by decide)
  have base : s.regs.rsp = (stack owner).base + BitVec.ofNat 64 48 := by
    rw [sp]
    change owner.regs.rsp - 248 - 8 = owner.regs.rsp - 304 + 48
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have stackByte : ∀ i < 8, (stack owner).Contains (s.regs.rsp + BitVec.ofNat 64 i) := by
    intro i fit
    rw [base]
    exact subset _ (Discv5.Bucket.X86_64.offset_in valid fit)
  exact ⟨fun i fit => ⟨stack owner, by simp [ownerReads], stackByte i fit⟩,
    fun i fit => entry.reads _ (by simp) _ (stackByte i fit)⟩

theorem endpoint_public {g api table socket deadline owner s t u v trace other}
    (entry : Entry g api table socket deadline owner) (pc : s.rip = endpointPC owner.rip)
    (sp : s.regs.rsp = localBase owner - 8)
    (leftEntry : Discv5.ShellEndpoint.X86_64.Entry .windows ⟨g.executable, g.readable, g.writable⟩ s)
    (source : Reads g owner s.regs.rdi 24)
    (left : Completed .windows s.rip (resume s) s trace t)
    (right : Completed .windows u.rip (resume u) u other v)
    (same : erase (hidden owner) s = erase (hidden owner) u) :
    trace = other ∧ erase (hidden owner) t = erase (hidden owner) v := by
  let code : Region := ⟨s.rip, (Discv5.ShellEndpoint.X86_64.image .windows).length⟩
  have listed : code ∈ linkedCode owner := by simp [code, pc, linkedCode]
  have visible : ∀ i < code.size, hidden owner (code.base + BitVec.ofNat 64 i) = false := by
    intro i fit
    apply decide_eq_false
    intro privateByte
    exact entry.immutable code (by simp [listed]) _ (by simp [ownerWrites]) _
      (Discv5.Bucket.X86_64.offset_in leftEntry.codeValid fit) privateByte
  have returnRead := child_return_read entry sp
  have grant := ((Discv5.ShellEndpoint.X86_64.prove .windows).memorySafety _ _ _ _ leftEntry left).1
  have visibleReturn := read_visible entry returnRead
  have pubRet : resume s = resume u := by
    have sameMem := congrArg Cpu.mem same
    rw [erase_eq_nonmemory same]
    exact eraseMemory_readN _ _ _ sameMem _ 8 visibleReturn
  obtain ⟨w, middle, matchFinal⟩ := endpoint_mirror visible
    (visible_region (read_visible entry source)) (visible_region visibleReturn) left grant same
  have pcEq : s.rip = u.rip :=
    (show (erase (hidden owner) s).rip = (erase (hidden owner) u).rip from congrArg Cpu.rip same)
  rw [← pcEq, ← pubRet] at right
  obtain ⟨rfl, obs⟩ := middle.unique right
  exact ⟨obs, matchFinal⟩

end Discv5.ShellReceive.X86_64.Windows
