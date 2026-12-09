import Proofs.Discv5CandidateInsertX86_64FindReference
import Proofs.Discv5CandidateFindX86_64Compute

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

structure ScanState (initial s : Cpu) (site : Site) (index : Nat) : Prop where
  cursor : Cursor initial site s
  stackPtr : s.regs.rsp = spillAddress initial 7
  scratchReg : s.regs.r15 = scratch initial
  lookupReg : s.regs.rbx = lookup initial
  nodeReg : s.regs.rbp = node initial
  countReg : s.regs.r13 = initial.mem.readSize .q (countAddress initial)
  indexReg : s.regs.r12 = BitVec.ofNat 64 index

def scanStartTrace (s : Cpu) : List Access :=
  [⟨sitePC s.rip 22, 4, some (countAddress s, 8), none⟩, event s.rip 23]

theorem scanStart {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (start : FindBranched initial s false) :
    ∃ t, Replay initial.rip (continuation initial) s (scanStartTrace initial) t ∧ ScanState initial t 24 0 := by
  let ea : Ea := {base := some .rbx, disp := 48}
  have location : ea.addr s (sitePC initial.rip 23) = countAddress initial := by
    simp [ea, Ea.addr, Ea.offset, Regs.get, start.lookupReg, countAddress]
  have loaded : s.mem.readSize .q (countAddress initial) = initial.mem.readSize .q (countAddress initial) :=
    start.cursor.frame.outside.countWord entry
  let u := movePC s .r13 (initial.mem.readSize .q (countAddress initial)) (sitePC initial.rip 23)
  have p22 := start.cursor.loadAt (j := 23) entry .r13 ea _ (countAddress initial) 4 rfl (by decide) rfl location loaded
  let t := retire 23 u
  have same : instructionAt 23 = Discv5.CandidateFind.X86_64.instructionAt 9 := by decide +kernel
  have old := Discv5.CandidateFind.X86_64.zeroIndex u p22.2.live
  have effect : Effect u t {u.regs with r12 := 0} (u.rip + 3#64) := by
    have stepEq : t = Discv5.CandidateFind.X86_64.retire 9 u := by
      simp only [t, retire, Discv5.CandidateFind.X86_64.retire, same]
    rw [stepEq]
    exact ⟨old.regs, old.pc, old.mem, old.ambientEq⟩
  have dst : u.rip + 3#64 = sitePC initial.rip 24 := p22.2.pc ▸ site_add _ 23 24 3 (by decide)
  have obs : observe u (instructionAt 23) = event initial.rip 23 := by
    change (⟨u.rip, 3, none, none⟩ : Access) = _
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) p22.2.pc
  have p23 := effect.atSite entry p22.2 rfl dst obs
  refine ⟨t, p22.1.append p23.1, p23.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [effect.regs]; exact start.stackPtr
  · rw [effect.regs]; exact start.scratchReg
  · rw [effect.regs]; exact start.lookupReg
  · rw [effect.regs]; exact start.nodeReg
  · rw [effect.regs]; rfl
  · rw [effect.regs]; rfl

end Discv5.CandidateInsert.X86_64
