import Proofs.Discv5SetEndpointRISCV64EntryWords
import Proofs.Discv5SetEndpointRISCV64ReplayPeer
import Proofs.Discv5SetEndpointRISCV64PublicCompleted

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)
set_option maxRecDepth 4096
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

private abbrev words (trace : List Event) := ∀ e ∈ trace, WordEventAligned e

private theorem word_fields {e : Access}
    (read : ∀ a, e.read = some (a,8) → a.toNat % 8 = 0)
    (write : ∀ a, e.write = some (a,8) → a.toNat % 8 = 0) : WordEventAligned (.caller e) := ⟨read,write⟩

private theorem wordless (s : Machine) (base : Address) (i : SiteIndex)
    (plain : dataSite i = false) :
    WordEventAligned (.caller (observe s (sitePC base i) (siteAt i))) := by
  unfold dataSite at plain
  apply word_fields
  · intro a h
    cases op : (siteAt i).scalar <;> simp_all [observe]
  · intro a h
    cases op : (siteAt i).scalar <;> simp_all [observe]

macro "wordless_caller" : tactic =>
  `(tactic| first | exact wordless _ _ _ rfl | (change WordEventAligned (.caller (observation _ _ _)); exact wordless _ _ _ rfl))

theorem word_trace_append {a b : List Event} (left : words a) (right : words b) : words (a ++ b) := by
  intro e member
  rcases List.mem_append.mp member with ha | hb
  · exact left e ha
  · exact right e hb

private theorem store_words (trace : List Discv5.StoreBE.RISCV64.Access) : words (trace.map Event.storeBE) := by
  intro e member
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp member
  constructor
  · intro a h; contradiction
  · intro a h; cases hWrite : old.write <;> simp [eventWrite,hWrite] at h

private theorem child_words {p : Placement} {s t : Machine} {base : Address} {trace : List Discv5.EntrySet.RISCV64.Access}
    (entry : Discv5.EntrySet.RISCV64.Entry p s base) (done : Discv5.EntrySet.RISCV64.Completed base s t trace) :
    words (trace.map Event.entrySet) := by
  intro e member
  obtain ⟨child,known,rfl⟩ := List.mem_map.mp member
  exact completed_entry_words entry done child known

private theorem save_words {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) (fit : n ≤ 13) : words (saveTrace p s base n fit) := by
  induction n with
  | zero =>
    intro e member
    simp only [saveTrace,List.mem_singleton] at member
    subst e
    wordless_caller
  | succ n ih =>
    rw [saveTrace]
    apply word_trace_append (ih (by omega))
    intro e member
    simp only [List.mem_singleton] at member
    subst e
    have op := (spill_opcode n (by omega) (saveSite ⟨n,by omega⟩) rfl).2.2
    have sp := push_sp p s base n
    apply word_fields
    · intro a h; simp [observe,op] at h
    · intro a h
      have address : a = spillSlot s n := by
        simpa [observe,op,baseRegister,sp,spillSlot,spill_offset_extend n (by omega)] using h.symm
      rw [address]
      exact (spill_slot entry n (by omega)).2

private theorem restore_words {p : Placement} {s start : Machine} {base : Address}
    (entry : Entry p s base) (sp : start.regs.get? .x2 = some (localStack s).base)
    (n : Nat) (fit : n ≤ 13) : words (restoreTrace s start base n fit) := by
  intro e member
  unfold restoreTrace at member
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
  have small : (i : Nat) < 13 := by have := i.isLt; omega
  have op := (restore_opcode i small ⟨63 + (i : Nat),by omega⟩ rfl).2.2
  have stack := (restored_keep s start base i .x2 (.inl rfl)).trans sp
  apply word_fields
  · intro a h
    have address : a = spillSlot s i := by
      simp only [observation,observe,op] at h
      change some (((restored s start base i).regs.get? .x2).getD 0 +
        (BitVec.ofNat 12 (8*(i : Nat))).signExtend 64,8) = some (a,8) at h
      simpa only [stack,spillSlot,spill_offset_extend i small,
        Option.getD_some,Option.some.injEq,Prod.mk.injEq,and_true] using h.symm
    rw [address]
    exact (spill_slot entry i small).2
  · intro a h; simp only [observation,observe,op] at h; contradiction

private theorem exit_words {p : Placement} {s start : Machine} {base : Address}
    (entry : Entry p s base) (sp : start.regs.get? .x2 = some (localStack s).base) :
    words (exitTrace s start base) := by
  unfold exitTrace
  apply word_trace_append (restore_words entry sp 13 (by decide))
  intro e h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> wordless_caller

private theorem family_words {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) : words (familyPublicTrace p s base) := by
  unfold familyPublicTrace loadFamilyPublicTrace setupPublicTrace
  apply word_trace_append
  · apply word_trace_append
    · apply word_trace_append (save_words entry 13 (by decide))
      intro e h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl <;> wordless_caller
    · intro e h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl
      · apply word_fields
        · intro a read
          have addr : a = endpointAddress s + 8#64 := by
            change some (((put s .x18 (endpointAddress s)).regs.get? .x18).getD 0 + 8#64,8) = some (a,8) at read
            simpa only [read_put,Option.getD_some,Option.some.injEq,Prod.mk.injEq,and_true] using read.symm
          rw [addr]
          exact aligned_add (by decide) entry.endpointAligned (by decide)
        · intro a h; contradiction
      · wordless_caller
  · intro e h
    simp only [List.mem_singleton] at h
    subst e
    wordless_caller

private theorem port_words {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) :
    words [.caller (observation (put s .x18 (endpointAddress s)) base 45),.caller (observation s base 46)] := by
  intro e h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · apply word_fields
    · intro a read
      have addr : a = endpointAddress s := by
        change some (((put s .x18 (endpointAddress s)).regs.get? .x18).getD 0 + 0#64,8) = some (a,8) at read
        simpa only [read_put,Option.getD_some,BitVec.add_zero,Option.some.injEq,Prod.mk.injEq,and_true] using read.symm
      rw [addr]
      exact entry.endpointAligned
    · intro a h; contradiction
  · wordless_caller

private theorem head_words {p : Placement} {initial s t : Machine} {base : Address}
    {child : List Discv5.EntrySet.RISCV64.Access}
    (entry : Entry p initial base) (v6 : Bool)
    (ready : Discv5.EntrySet.RISCV64.Entry p s (entrySetPC base))
    (call : Discv5.EntrySet.RISCV64.Completed (entrySetPC base) s t child) :
    words (DispatchPublicTrace p initial base v6 child) := by
  unfold DispatchPublicTrace
  refine word_trace_append (word_trace_append (word_trace_append ?_ (child_words ready call)) ?_) (port_words entry)
  · cases v6
    · simp only [Bool.false_eq_true,if_false,ipv4EntryPublicTrace,ipv4ArgumentsPublicTrace]
      refine word_trace_append (word_trace_append (family_words entry) ?_) ?_
      · intro e h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> wordless_caller
      · intro e h
        simp only [List.mem_singleton] at h
        subst e
        wordless_caller
    · simp only [if_true,ipv6EntryPublicTrace,ipv6ArgumentsPublicTrace]
      refine word_trace_append (word_trace_append (word_trace_append (family_words entry) ?_) ?_) ?_
      · intro e h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl <;> wordless_caller
      · intro e h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> wordless_caller
      · intro e h
        simp only [List.mem_singleton] at h
        subst e
        wordless_caller
  · cases v6 <;> intro e h <;>
      simp only [Bool.false_eq_true,if_false,if_true,ipv4PortSetupTail,ipv6PortSetupTail,List.mem_cons,List.not_mem_nil,or_false] at h
    · rcases h with rfl | rfl | rfl | rfl | rfl <;> wordless_caller
    · rcases h with rfl | rfl | rfl | rfl <;> wordless_caller

private theorem store_head_words (p : Placement) (s : Machine) (base : Address) : words (toStoreTrace p s base) := by
  unfold toStoreTrace widthTrace
  apply word_trace_append
  · apply word_trace_append
    · intro e h
      simp only [registerTrace,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl <;> wordless_caller
    · split
      · intro e h
        simp only [registerTrace,List.map_cons,List.map_nil,List.mem_singleton] at h
        subst e
        wordless_caller
      · simp [words]
  · intro e h
    simp only [registerTrace,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> wordless_caller

private def callerSiteMotion (i : SiteIndex) : Option Int :=
  if i = 0 then some (-128) else if i = 76 then some 128 else none

private theorem caller_motion_observe (s : Machine) (base : Address) (i : SiteIndex) :
    stackMotion base (.caller (observe s (sitePC base i) (siteAt i))) = callerSiteMotion i := by
  have check : ∀ j : SiteIndex,
      ((BitVec.ofNat 64 (siteAt j).offset = 0#64) ↔ j = 0) ∧
      ((BitVec.ofNat 64 (siteAt j).offset = 200#64) ↔ j = 76) := by decide +kernel
  change (if base + _ = base then _ else if base + _ = base + _ then _ else _) = _
  have alloc : base + BitVec.ofNat 64 (siteAt i).offset = base ↔ i = 0 := calc
    _ ↔ base + BitVec.ofNat 64 (siteAt i).offset = base + 0#64 := by rw [BitVec.add_zero]
    _ ↔ _ := (BitVec.add_right_inj base).trans (check i).1
  simp only [alloc,BitVec.add_right_inj,(check i).2,callerSiteMotion]

private theorem caller_motion_obs (s : Machine) (base : Address) (i : SiteIndex) :
    stackMotion base (.caller (observation s base i)) = callerSiteMotion i :=
  caller_motion_observe s base i

macro "caller_motions" : tactic =>
  `(tactic| simp only [List.filterMap_append,List.filterMap_cons,List.filterMap_nil,caller_motion_obs,
    callerSiteMotion,List.append_nil] <;> rfl)

private theorem save_motion (p : Placement) (s : Machine) (base : Address) (n : Nat) (fit : n ≤ 13) :
    (saveTrace p s base n fit).filterMap (stackMotion base) = [-128] := by
  induction n with
  | zero => simp only [saveTrace,List.filterMap_cons,List.filterMap_nil,caller_motion_observe]; rfl
  | succ n ih =>
    have h : ∀ i : Fin 13, callerSiteMotion (saveSite i) = none := by decide +kernel
    simp only [saveTrace,List.filterMap_append,ih (by omega),List.filterMap_cons,List.filterMap_nil,
      caller_motion_observe,h,List.append_nil]

private theorem restore_motion (s start : Machine) (base : Address) (n : Nat) (fit : n ≤ 13) :
    (restoreTrace s start base n fit).filterMap (stackMotion base) = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro e seen
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp seen
  rw [caller_motion_obs]
  have low : (⟨63+(i : Nat),by have := i.isLt; omega⟩ : SiteIndex) ≠ 0 := by
    intro h; have eq := congrArg Fin.val h; change 63+(i : Nat) = 0 at eq; omega
  have high : (⟨63+(i : Nat),by have := i.isLt; omega⟩ : SiteIndex) ≠ 76 := by
    intro h; have eq := congrArg Fin.val h; change 63+(i : Nat) = 76 at eq; have := i.isLt; omega
  simp only [callerSiteMotion,if_neg low,if_neg high]

private theorem exit_motion (s start : Machine) (base : Address) :
    (exitTrace s start base).filterMap (stackMotion base) = [128] := by
  simp only [exitTrace,List.filterMap_append,restore_motion,List.nil_append]
  caller_motions

private theorem family_motion (p : Placement) (s : Machine) (base : Address) :
    (familyPublicTrace p s base).filterMap (stackMotion base) = [-128] := by
  simp only [familyPublicTrace,loadFamilyPublicTrace,setupPublicTrace,List.filterMap_append,save_motion]
  caller_motions

private theorem child_motion {p : Placement} {s t : Machine} {base : Address}
    {trace : List Discv5.EntrySet.RISCV64.Access}
    (ready : Discv5.EntrySet.RISCV64.Entry p s (entrySetPC base))
    (call : Discv5.EntrySet.RISCV64.Completed (entrySetPC base) s t trace) :
    (trace.map Event.entrySet).filterMap (stackMotion base) = [-112,112] := by
  rw [List.filterMap_map]
  exact completed_entry_motion ready call

private theorem head_motion {p : Placement} {initial s t : Machine} {base : Address}
    {child : List Discv5.EntrySet.RISCV64.Access} (v6 : Bool)
    (ready : Discv5.EntrySet.RISCV64.Entry p s (entrySetPC base))
    (call : Discv5.EntrySet.RISCV64.Completed (entrySetPC base) s t child) :
    (DispatchPublicTrace p initial base v6 child).filterMap (stackMotion base) = [-128,-112,112] := by
  cases v6 <;>
    simp only [DispatchPublicTrace,Bool.false_eq_true,if_false,if_true,ipv4EntryPublicTrace,
      ipv4ArgumentsPublicTrace,ipv6EntryPublicTrace,ipv6ArgumentsPublicTrace,ipv4PortSetupTail,ipv6PortSetupTail,
      List.filterMap_append,child_motion ready call,family_motion] <;> caller_motions

private theorem store_motion (trace : List Discv5.StoreBE.RISCV64.Access) (base : Address) :
    (trace.map Event.storeBE).filterMap (stackMotion base) = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro e seen
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp seen
  rfl

private theorem to_store_motion (p : Placement) (s : Machine) (base : Address) :
    (toStoreTrace p s base).filterMap (stackMotion base) = [] := by
  unfold toStoreTrace widthTrace
  by_cases small : (port p s).toNat < 256
  · simp only [if_pos small,registerTrace,List.map_cons,List.map_nil]; caller_motions
  · simp only [if_neg small,registerTrace,List.map_cons,List.map_nil]; caller_motions

private theorem finish_with_words {p : Placement} {s a : Machine} {base : Address}
    (entry : Entry p s base) (cursor : Cursor p s base 62 a) {value : Address}
    (known : a.regs.get? .x22 = some value) (spill : SpillIntact p s a) :
    ∃ t trace, Replay p base (link s) a trace t ∧ t.regs.get? .PC = some (link s) ∧ words trace ∧
      trace.filterMap (stackMotion base) = [128] := by
  obtain ⟨move,next⟩ := cursor.moveAt (j := (63 : SiteIndex)) entry .x10 .x22 value
    (by simpa [prepared,Gpr.read,read_put_other] using known) rfl rfl
  obtain ⟨t,tail,frame,returned,_⟩ := exit_endpoint entry next.frame
    (by simpa [sitePC,siteAt,sites] using next.pc) next.stack (spill_intact_memory spill rfl)
  refine ⟨t,_,move.append tail,returned,word_trace_append ?_ (exit_words entry next.stack),?_⟩
  · intro e h
    simp only [List.mem_singleton] at h
    subst e
    wordless_caller
  · simp only [List.filterMap_append,exit_motion]
    caller_motions

def CanonicalStackMotions (base : Address) (trace : List Event) : Prop :=
  trace.filterMap (stackMotion base) = [-128,128] ∨
  trace.filterMap (stackMotion base) = [-128,-112,112,128] ∨
  trace.filterMap (stackMotion base) = [-128,-112,112,-112,112,128]

theorem completed_word_alignment_and_motion {p : Placement} {s t : Machine} {base : Address} {trace : List Event}
    (entry : Entry p s base) (done : Completed p base s t trace) :
    words trace ∧ CanonicalStackMotions base trace := by
  have supported (v6 : Bool) (valid : family p s = if v6 then 6#64 else 4#64) :
      words trace ∧ CanonicalStackMotions base trace := by
    obtain ⟨first,old,start,copied,beginning,sp,ret,child,frame,loans,mem,state,ready,zero,nonzero⟩ :=
      dispatch_public entry v6 valid
    have wordsBegin := head_words entry v6 ready child
    by_cases portZero : port p s = 0#64
    · obtain ⟨cursor,known,spill⟩ := zero portZero
      obtain ⟨finish,tail,finishRun,returned,more,lastMotion⟩ := finish_with_words entry cursor known spill
      rw [(completed_trace_unique done ⟨beginning.append finishRun,returned⟩).1]
      refine ⟨word_trace_append wordsBegin more,.inr (.inl ?_)⟩
      rw [List.filterMap_append,head_motion v6 ready child,lastMotion]
      rfl
    · obtain ⟨storeA,outA,secondA,midA,storeTraceA,childA,runA,storeSPA,storeRetA,storeReadyA,storeDoneA,
        secondSPA,secondRetA,cA,frameA,stateA,keyA,sizeA,valueA,widthA,statusA,
        firstFrameA,firstLoansA,firstMemA,firstStateA,firstReadyA,firstResultA,readyA,doneA,resultA,
        retainedA,pointerA,portA,portWidthA,bytesA,spillA⟩ := port_public_after_second entry v6 (nonzero portZero)
      obtain ⟨combine,c⟩ := cA.orAt (j := (62 : SiteIndex)) entry .x22 .x22 .x10 (firstCode p first) (firstCode p secondA)
        (by simpa [prepared,Gpr.read,read_put_other] using statusA)
        (by simpa [prepared,Gpr.read,read_put_other] using resultA.1) rfl rfl
      obtain ⟨finish,tail,finishRun,returned,more,lastMotion⟩ := finish_with_words entry c (value := firstCode p first ||| firstCode p secondA)
        (by rw [writeAdvance,prepared,Gpr.write,read_put_other _ _ _ _ (by decide),read_put])
        (spill_intact_memory spillA rfl)
      have joined := (runA.append combine).append finishRun
      have full := beginning.append joined
      rw [(completed_trace_unique done ⟨full,returned⟩).1]
      refine ⟨word_trace_append wordsBegin (word_trace_append (word_trace_append ?_ ?_) more),.inr (.inr ?_)⟩
      · apply word_trace_append (word_trace_append (word_trace_append (store_head_words p s base)
          (store_words storeTraceA)) _) (child_words readyA doneA)
        intro e h
        simp only [registerTrace,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> wordless_caller
      · intro e h
        simp only [List.mem_singleton] at h
        subst e
        wordless_caller
      · simp only [List.filterMap_append,head_motion v6 ready child,to_store_motion,store_motion,
          child_motion readyA doneA,lastMotion,registerTrace,List.map_cons,List.map_nil,List.nil_append]
        caller_motions
  by_cases is4 : family p s = 4#64
  · exact supported false is4
  · by_cases is6 : family p s = 6#64
    · exact supported true is6
    · obtain ⟨start,path,c,known,spill⟩ := unsupported_dispatch_public entry is4 is6
      obtain ⟨finish,tail,finishRun,returned,more,lastMotion⟩ := finish_with_words entry c known spill
      rw [(completed_trace_unique done ⟨path.append finishRun,returned⟩).1]
      refine ⟨word_trace_append (word_trace_append (family_words entry) ?_) more,.inl ?_⟩
      · intro e h
        simp only [registerTrace,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl <;> wordless_caller
      · simp only [List.filterMap_append,family_motion,lastMotion,registerTrace,List.map_cons,List.map_nil]
        caller_motions

theorem completed_word_alignment {p : Placement} {s t : Machine} {base : Address} {trace : List Event}
    (entry : Entry p s base) (done : Completed p base s t trace) : ∀ e ∈ trace, WordEventAligned e :=
  (completed_word_alignment_and_motion entry done).1

theorem completed_peer_suffix {p : Placement} {initial s t : Machine} {base peer : Address}
    {byte : BitVec 8} {trace : List Event} {n : Nat}
    (entry : Entry p initial base) (done : Completed p base initial t trace)
    (actual : NativeRun (link initial) initial n s) (outside : PeerOutside p initial base peer) :
    ObservedNativeRun base (link initial) (Discv5.StoreBE.RISCV64.patchRAM s peer byte)
      (trace.drop n) (Discv5.StoreBE.RISCV64.patchRAM t peer byte) :=
  completed_peer_suffix_with_alignment entry done actual outside (completed_word_alignment entry done)

end Discv5.SetEndpoint.RISCV64
