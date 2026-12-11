import ImportedProofs.Discv5MessageDecrypt.X86_64.OpenEntry

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.AES128GCMAE.X86_64 (ReadRegion)
open Crypto.HMACSHA256 (regionSlice)

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

def tailSites : List (Nat × Instr) :=
  [(132, compareStatus), (136, acceptedBranch), (138, rejected), (143, release),
   (150, restoreReg .r15 2), (152, restoreReg .r14 2), (154, restoreReg .r13 2),
   (156, restoreReg .r12 2), (158, restoreReg .rbp 1), (159, restoreReg .rbx 1),
   (160, returnInst)]

set_option cbv.warning false in
theorem tail_sites : staticSites afterOpen 132 161 = tailSites := by cbv

theorem tail_member {wc wg : UInt32} {off : Nat} {instruction : Instr}
    (member : (off, instruction) ∈ tailSites) : (off, instruction) ∈ linkedSites wc wg := by
  unfold linkedSites
  repeat apply List.mem_append_right
  rwa [tail_sites]

private theorem pop_data (s : Cpu) (r : GPR) (len : Nat) :
    Crypto.AES128CTR.X86_64.ctrAccesses s (restoreReg r len) =
      some [⟨false, s.regs.get .rsp, 8⟩] := by
  cases r <;> rfl

private theorem pop_step {base : Val} {wc wg : UInt32} {a : Authority} {x : Cpu}
    {site len : Nat} {r : GPR}
    (code : CodeAuthority (chunks wc wg) base a)
    (member : (site, restoreReg r len) ∈ tailSites) (pc : x.rip = base + BitVec.ofNat 64 site)
    (live : x.ms = none) (siteFit : site + len ≤ extent)
    (grants : DataGrants a [⟨false, x.regs.get .rsp, 8⟩]) :
    WrapperStep base wc wg a x site (restoreReg r len) [⟨false, x.regs.get .rsp, 8⟩] :=
  wrapper_step code (tail_member member) pc live siteFit (.scalar ⟨.pop r, rfl⟩)
    (pop_data x r len) grants

theorem restore_path {base : Val} {wc wg : UInt32} {a : Authority} {original s : Cpu}
    (rights : CodeAuthority (chunks wc wg) base a)
    (saved : ReadRegion a (saves original))
    (caller : ReadRegion a (callerReturn original))
    (pc : s.rip = base + 143#64) (live : s.ms = none) (sp : s.regs.get .rsp = privateStack original) :
    ∃ events, WrapperPath base wc wg a s (restore ++ [returnInst]) events
      (step returnInst (executeLinear restore s)) := by
  have saveBase : (saves original).base = s.regs.get .rsp + 1320#64 := by
    rw [sp]
    change original.regs.rsp - 2912#64 + 2864#64 = original.regs.rsp - 1368#64 + 1320#64
    bv_omega
  have returnBase : (saves original).base + 48#64 = (callerReturn original).base := by
    change original.regs.rsp - 2912#64 + 2864#64 + 48#64 = original.regs.rsp
    bv_omega
  let a0 := step release s
  have a0PC : a0.rip = base + 150#64 := by
    simp [a0, step_release _ live, pc, BitVec.add_assoc]
  have a0SP : a0.regs.get .rsp = (saves original).base + 0#64 := by
    simp [a0, step_release _ live, saveBase]
  have a0Live : a0.ms = none := by rw [show a0 = _ from step_release s live]; exact live
  have first : WrapperStep base wc wg a s 143 release [] :=
    wrapper_step rights (tail_member (by simp [tailSites, release])) pc live (by decide)
      (.scalar ⟨.bin .add .q (.reg .rsp) (.imm 1320), rfl⟩) rfl (empty_data a)
  have p0 : WrapperStep base wc wg a a0 150 (restoreReg .r15 2) [⟨false, a0.regs.get .rsp, 8⟩] :=
    pop_step rights (by simp [tailSites, restoreReg]) a0PC a0Live (by decide)
      (by rw [a0SP]; exact read_data saved 0 8 (show 0+8 ≤ 48 by decide))
  let a1 := step (restoreReg .r15 2) a0
  have step0 := step_restore a0 a0Live .r15 2 (by decide)
  have a1PC : a1.rip = base + 152#64 := by
    simp [a1, step0, a0PC, BitVec.add_assoc]
  have a1SP : a1.regs.get .rsp = (saves original).base + 8#64 := by
    simp [a1, step0, Regs.get_set_ne, a0SP]
  have a1Live : a1.ms = none := by simp [a1, step0, a0Live]
  have p1 : WrapperStep base wc wg a a1 152 (restoreReg .r14 2) [⟨false, a1.regs.get .rsp, 8⟩] :=
    pop_step rights (by simp [tailSites, restoreReg]) a1PC a1Live (by decide)
      (by rw [a1SP]; exact read_data saved 8 8 (show 8+8 ≤ 48 by decide))
  let a2 := step (restoreReg .r14 2) a1
  have step1 := step_restore a1 a1Live .r14 2 (by decide)
  have a2PC : a2.rip = base + 154#64 := by
    simp [a2, step1, a1PC, BitVec.add_assoc]
  have a2SP : a2.regs.get .rsp = (saves original).base + 16#64 := by
    simp [a2, step1, Regs.get_set_ne, a1SP, BitVec.add_assoc]
  have a2Live : a2.ms = none := by simp [a2, step1, a1Live]
  have p2 : WrapperStep base wc wg a a2 154 (restoreReg .r13 2) [⟨false, a2.regs.get .rsp, 8⟩] :=
    pop_step rights (by simp [tailSites, restoreReg]) a2PC a2Live (by decide)
      (by rw [a2SP]; exact read_data saved 16 8 (show 16+8 ≤ 48 by decide))
  let a3 := step (restoreReg .r13 2) a2
  have step2 := step_restore a2 a2Live .r13 2 (by decide)
  have a3PC : a3.rip = base + 156#64 := by
    simp [a3, step2, a2PC, BitVec.add_assoc]
  have a3SP : a3.regs.get .rsp = (saves original).base + 24#64 := by
    simp [a3, step2, Regs.get_set_ne, a2SP, BitVec.add_assoc]
  have a3Live : a3.ms = none := by simp [a3, step2, a2Live]
  have p3 : WrapperStep base wc wg a a3 156 (restoreReg .r12 2) [⟨false, a3.regs.get .rsp, 8⟩] :=
    pop_step rights (by simp [tailSites, restoreReg]) a3PC a3Live (by decide)
      (by rw [a3SP]; exact read_data saved 24 8 (show 24+8 ≤ 48 by decide))
  let a4 := step (restoreReg .r12 2) a3
  have step3 := step_restore a3 a3Live .r12 2 (by decide)
  have a4PC : a4.rip = base + 158#64 := by
    simp [a4, step3, a3PC, BitVec.add_assoc]
  have a4SP : a4.regs.get .rsp = (saves original).base + 32#64 := by
    simp [a4, step3, Regs.get_set_ne, a3SP, BitVec.add_assoc]
  have a4Live : a4.ms = none := by simp [a4, step3, a3Live]
  have p4 : WrapperStep base wc wg a a4 158 (restoreReg .rbp 1) [⟨false, a4.regs.get .rsp, 8⟩] :=
    pop_step rights (by simp [tailSites, restoreReg]) a4PC a4Live (by decide)
      (by rw [a4SP]; exact read_data saved 32 8 (show 32+8 ≤ 48 by decide))
  let a5 := step (restoreReg .rbp 1) a4
  have step4 := step_restore a4 a4Live .rbp 1 (by decide)
  have a5PC : a5.rip = base + 159#64 := by
    simp [a5, step4, a4PC, BitVec.add_assoc]
  have a5SP : a5.regs.get .rsp = (saves original).base + 40#64 := by
    simp [a5, step4, Regs.get_set_ne, a4SP, BitVec.add_assoc]
  have a5Live : a5.ms = none := by simp [a5, step4, a4Live]
  have p5 : WrapperStep base wc wg a a5 159 (restoreReg .rbx 1) [⟨false, a5.regs.get .rsp, 8⟩] :=
    pop_step rights (by simp [tailSites, restoreReg]) a5PC a5Live (by decide)
      (by rw [a5SP]; exact read_data saved 40 8 (show 40+8 ≤ 48 by decide))
  let a6 := step (restoreReg .rbx 1) a5
  have step5 := step_restore a5 a5Live .rbx 1 (by decide)
  have a6PC : a6.rip = base + 160#64 := by
    simp [a6, step5, a5PC, BitVec.add_assoc]
  have a6SP : a6.regs.get .rsp = (saves original).base + 48#64 := by
    simp [a6, step5, Regs.get_set_ne, a5SP, BitVec.add_assoc]
  have a6Live : a6.ms = none := by simp [a6, step5, a5Live]
  have last : WrapperStep base wc wg a a6 160 returnInst [⟨false, a6.regs.get .rsp, 8⟩] := by
    apply wrapper_step rights (tail_member (by simp [tailSites, returnInst])) a6PC a6Live (by decide)
      (.scalar ⟨.ret, rfl⟩) rfl
    rw [a6SP, returnBase, ← BitVec.add_zero (callerReturn original).base]
    exact read_data caller 0 8 (show 8 ≤ 8 by decide)
  exact ⟨_, .cons first (.cons p0 (.cons p1 (.cons p2 (.cons p3 (.cons p4 (.cons p5 (.cons last (.nil _))))))))⟩

theorem rejected_path {base : Val} {wc wg : UInt32} {a : Authority} {s : Cpu}
    (rights : CodeAuthority (chunks wc wg) base a) (pc : s.rip = base + 138#64) (live : s.ms = none) :
    ∃ events, WrapperPath base wc wg a s [rejected] events (step rejected s) := by
  exact ⟨_, .cons (wrapper_step rights (tail_member (by simp [tailSites, rejected])) pc live
    (by decide) (.scalar ⟨.mov .d (.reg .rax) (.imm 7), rfl⟩) rfl (empty_data a)) (.nil _)⟩

theorem redirect_path {base : Val} {wc wg : UInt32} {a : Authority} {s : Cpu}
    (rights : CodeAuthority (chunks wc wg) base a) (pc : s.rip = base + 132#64) (live : s.ms = none) :
    ∃ events, WrapperPath base wc wg a s
      ([compareStatus, acceptedBranch] ++ if s.regs.get .rax = 3#64 then [rejected] else [])
      events (redirectStatus s) ∧
      events = [(base + 132#64, compareStatus, []), (base + 136#64, acceptedBranch, [])] ++
        if s.regs.get .rax = 3#64 then [(base + 138#64, rejected, [])] else [] := by
  let test := step compareStatus s
  have testEq : test =
      {s with flags := Flags.sub .q (s.regs.get .rax) 3#64 s.flags, rip := s.rip + 4#64} := by
    unfold test compareStatus
    rw [step_cmp_reg_imm _ _ _ live]
    simp [Cpu.getReg, Value.trunc_q]
  have testLive : test.ms = none := by rw [testEq]; exact live
  have testPC : test.rip = base + 136#64 := by rw [testEq, pc, BitVec.add_assoc]; rfl
  have cmp : WrapperStep base wc wg a s 132 compareStatus [] :=
    wrapper_step rights (tail_member (by simp [tailSites, compareStatus])) pc live (by decide)
      (.scalar ⟨.bin .cmp .q (.reg .rax) (.imm 3), rfl⟩) rfl (empty_data a)
  have branch : WrapperStep base wc wg a test 136 acceptedBranch [] :=
    wrapper_step rights (tail_member (by simp [tailSites, acceptedBranch])) testPC testLive (by decide)
      (.scalar ⟨.branch .ne 5, rfl⟩) rfl (empty_data a)
  have testStatus : Cc.ne.eval test.flags = decide (s.regs.get .rax ≠ 3#64) := by
    rw [testEq]
    exact test_status _ _
  by_cases good : Cc.ne.eval test.flags = true
  · have final : redirectStatus s = step acceptedBranch test := by
      change (if Cc.ne.eval test.flags then _ else _) = _
      rw [if_pos good]
    have statusOK : s.regs.get .rax ≠ 3#64 := of_decide_eq_true (testStatus ▸ good)
    rw [final, if_neg statusOK, List.append_nil]
    exact ⟨_, .cons cmp (.cons branch (.nil _)), by rw [pc, testPC, if_neg statusOK]; rfl⟩
  · have target : canonical (test.rip + 2#64 + 5#64) = true := by
      rw [testPC, show base + 136#64 + 2#64 + 5#64 = base + 143#64 by bv_omega]
      exact (rights.code 143 (by rw [chunks_length]; decide)).1
    have stepBranch := conditional_state test testLive .ne 5#64 target
    have falls : step acceptedBranch test = {test with rip := base + 138#64} := by
      change step ⟨.jcc .ne 5#64, 2⟩ test = _
      rw [stepBranch, if_neg good, testPC, BitVec.add_assoc]
      rfl
    have hoppedPC : (step acceptedBranch test).rip = base + 138#64 := by rw [falls]
    have hoppedLive : (step acceptedBranch test).ms = none := by rw [falls]; exact testLive
    have statusFail : s.regs.get .rax = 3#64 := by
      by_contra ne
      apply good
      rw [testStatus, decide_eq_true ne]
    obtain ⟨third, tail⟩ := rejected_path rights hoppedPC hoppedLive
    have tailExact : third = [(base + 138#64, rejected, [])] := by
      rw [tail.trace]
      simp only [linearTrace, hoppedPC]
      rfl
    have final : redirectStatus s = step rejected (step acceptedBranch test) := by
      change (if Cc.ne.eval test.flags then _ else _) = _
      rw [if_neg good]
    rw [final, if_pos statusFail]
    exact ⟨_, .cons cmp (.cons branch tail), by rw [pc, testPC, tailExact, if_pos statusFail]; rfl⟩

end Discv5.MessageDecrypt.X86_64
