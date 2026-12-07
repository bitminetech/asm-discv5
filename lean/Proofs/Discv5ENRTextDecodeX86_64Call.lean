import Proofs.Discv5ENRTextDecodeX86_64Core

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline

def beforeReturnTrace (s : Cpu) : List Access :=
  spillTrace s ++ ingress s.rip (text s) ++
    if (count s).toNat < 4 then [] else
      prefixTrace s.rip s ++ if prefixMatches s then afterPrefixTrace s else []

def fullTrace (s : Cpu) : List Access := beforeReturnTrace s ++ restores s

set_option maxHeartbeats 6000000 in
theorem before_return {s : Cpu} (entry : Entry s) :
    ∃ t, Retires s.rip s (beforeReturnTrace s) t ∧ Cursor s.rip 89 t ∧ ReadyToReturn s t := by
  obtain ⟨u,ru,cu,ureg,saved,ret,frame⟩ := prologue entry
  have mem := ru.memory
  change u.mem = initialSpills s at mem
  have textEq : u.regs.rdi = s.regs.rdi := by rw [ureg]; rfl
  have recordEq : u.regs.rsi = s.regs.rsi := by rw [ureg]; rfl
  have countStable := count_preserved entry textEq frame
  have offsetStable := preserve_text_offset entry textEq frame
  have outputStable : u.mem.readN (record s) 8 = size s :=
    save_span_read frame (by simpa using output_span entry (off:=0) (n:=8) (by omega)) entry.stackRecordSeparate
  obtain ⟨v,rv,cv,vreg,vmem⟩ := read_count entry cu
  rw [countStable] at cv vreg
  rw [textEq] at rv
  have stackEq : v.regs.rsp = s.regs.rsp-56#64 := by rw [vreg,ureg]; rfl
  have invalidCode : v.regs.rax = 5#64 := by rw [vreg]; rfl
  by_cases short : (count s).toNat < 4
  · rw [if_pos short] at cv
    have failed : result s = .invalidText := by simp [outcome_of_payload,payload_of_short s short]
    refine ⟨v,?_,cv,?_⟩
    · simpa only [beforeReturnTrace,short,if_true,List.append_nil] using ru.trans rv
    · exact ⟨by simp [returnedMemory,failed,vmem,mem],stackEq,by rw [failed]; exact invalidCode⟩
  rw [if_neg short] at cv
  have large : 4 ≤ (count s).toNat := by omega
  obtain ⟨w,rw',cw,wreg,wmem⟩ := check_prefix entry cv
  have inputV : v.regs.rdi = s.regs.rdi := by rw [vreg]; exact textEq
  have addrV : prefixAddress v = textStart s := by
    change v.regs.rdi + v.mem.readN (v.regs.rdi+8#64) 8 = _
    rw [vmem,inputV.trans textEq.symm]
    change text u + offset u = _
    rw [show text u = text s from textEq,offsetStable]
    rfl
  have checkRead := save_span_read frame (text_prefix_span entry large) entry.stackTextSeparate
  have checkEq : prefixMatches v = prefixMatches s := by
    unfold prefixMatches
    rw [addrV,vmem,checkRead]
    rfl
  have pTrace : prefixTrace s.rip v = prefixTrace s.rip s := by
    unfold prefixTrace
    rw [inputV,addrV]
    rfl
  rw [pTrace] at rw'
  rw [checkEq] at cw
  cases validPrefix : prefixMatches s with
  | false =>
    have failed : result s = .invalidText := by
      simp [outcome_of_payload,payload_of_bad_prefix s large validPrefix]
    refine ⟨w,?_,?_,?_⟩
    · simpa only [beforeReturnTrace,short,if_false,validPrefix,Bool.false_eq_true,List.append_nil,List.append_assoc]
        using ru.trans (rv.trans rw')
    · simpa only [validPrefix,Bool.false_eq_true,if_false] using cw
    · refine ⟨by simp [returnedMemory,failed,wmem,vmem,mem],?_,?_⟩
      · rw [wreg]
        exact stackEq
      · rw [failed,wreg]
        exact invalidCode
  | true =>
    have prep : AfterPrefix s w := by
      have wMem := wmem.trans vmem
      refine ⟨wMem.trans mem,?_,?_,?_,?_,?_,wMem.symm ▸ preserve_body entry large frame,wMem.symm ▸ outputStable⟩
      · rw [wreg]
        exact addrV
      · rw [wreg,vreg]
        rfl
      · rw [wreg,vreg]
        exact recordEq
      · rw [wreg]
        exact stackEq
      · rw [wreg]
        exact invalidCode
    have next : Cursor s.rip 16 w := by simpa only [validPrefix,if_true] using cw
    obtain ⟨t,rt,ct,ready⟩ := run_after_prefix entry next prep validPrefix large
    refine ⟨t,?_,ct,ready⟩
    simpa only [beforeReturnTrace,short,if_false,validPrefix,if_true,List.append_assoc]
      using ru.trans (rv.trans (rw'.trans rt))

structure ExitABI (s t : Cpu) : Prop where
  pc : t.rip = continuation s
  stack : t.regs.rsp = s.regs.rsp+8#64
  rbx : t.regs.rbx = s.regs.rbx
  rbp : t.regs.rbp = s.regs.rbp
  r12 : t.regs.r12 = s.regs.r12
  r13 : t.regs.r13 = s.regs.r13
  r14 : t.regs.r14 = s.regs.r14
  r15 : t.regs.r15 = s.regs.r15
  environment : protectedEnvironment t = protectedEnvironment s

set_option maxHeartbeats 3000000 in
theorem full_call {s : Cpu} (entry : Entry s) :
    ∃ t, Retires s.rip s (fullTrace s) t ∧ t.mem = returnedMemory s ∧
      t.regs.rax = (result s).status ∧ ExitABI s t := by
  obtain ⟨u,ru,cu,ready⟩ := before_return entry
  obtain ⟨p,rp,cp,reg,saved,ret,frame⟩ := prologue entry
  have pMem : p.mem = initialSpills s := rp.memory
  have savedReturn {addr : Address} (grant : span (stackExtent s) addr 8) :
      u.mem.readN addr 8 = p.mem.readN addr 8 := by
    apply readN_frame
    intro i hi
    rw [ready.memory,pMem]
    exact returned_frame entry _ (fun belongs => entry.stackRecordSeparate _ belongs (grant i hi))
  have keptSaves : ∀ i < 6, u.mem.readN (wordAddress s i) 8 = s.regs.get saves[i]! := by
    intro i hi
    exact (savedReturn (saved_range entry i hi)).trans (saved i hi)
  have keptReturn := (savedReturn (return_range entry)).trans ret
  obtain ⟨t,rt,rip,mem,regs⟩ := epilogue entry cu ready.stack keptSaves keptReturn
  have run := ru.trans rt
  refine ⟨t,run,mem.trans ready.memory,?_,⟨rip,?_,?_,?_,?_,?_,?_,?_,run.frame⟩⟩
  · rw [regs]; exact ready.status
  all_goals rw [regs]

end Discv5.ENRTextDecode.X86_64
