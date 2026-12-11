import ImportedProofs.Discv5RandomX86_64.Loop

namespace Discv5.Random.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Discv5.Reseed.X86_64
  (locals privateStack geometry originalReturn savedMemory spills storeSlots read_word_congr
    restore restore_regs)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
attribute [local irreducible] Mem.readSize Mem.writeSize

def initialKey (s : Cpu) : Reference.Key :=
  fun i => s.mem.read ((keyState s).base + BitVec.ofNat 64 i.val)

def initialCounter (s : Cpu) : Reference.Counter :=
  s.mem.readSize .q (countState s).base

structure Result (s t : Cpu) : Prop where
  live : t.ms = none
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  preserved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  countValue : t.mem.readSize .q (countState s).base =
    Reference.finalCounter (initialCounter s) (output s).bytes
  outBytes : ∀ i < (output s).bytes, t.mem.read ((output s).base + BitVec.ofNat 64 i) =
    (Reference.outputByte (initialKey s) (initialCounter s) i).toBitVec
  frame : ∀ p, ¬(privateStack s).Contains p → ¬(countState s).Contains p → ¬(output s).Contains p →
    t.mem.read p = s.mem.read p

theorem Serial.append {base sha d orig authority s m t before after}
    (one : Serial base sha d orig authority s before m) (two : Serial base sha d orig authority m after t) :
    Serial base sha d orig authority s (before ++ after) t := by
  induction one with
  | done => exact two
  | localRun p a _ ih => rw [List.append_assoc]; exact .localRun p a (ih two)
  | digestRun p a _ ih => rw [List.append_assoc]; exact .digestRun p a (ih two)

theorem init_frame {base sha d authority s}
    (entry : Entry base sha d s authority) (p : Val) (outside : ¬(privateStack s).Contains p) :
    (run prologue s).mem.read p = s.mem.read p := by
  have saves := (prologue_result s entry.live).2.2.2.2.2.2
  have form : savedMemory s = storeSlots (locals s) s.mem (spills s) := rfl
  rw [saves,form]
  apply slot_frame
  · have geo := geometry s entry.stackBelow
    exact caller_outside_delta ⟨locals s,152⟩ geo.localValid p
      (fun h => outside (geo.localInside.contained _ h))
  · intro slot member
    have known : slot.1 ∈ (spills s).map Prod.fst := List.mem_map_of_mem member
    have fit : ∀ off ∈ [144,136,128,120,112,104], off + 8 ≤ 152 := by decide
    exact fit _ known

theorem init_key {base sha d authority s} (entry : Entry base sha d s authority) :
    sourceKey (run prologue s) = initialKey s := by
  funext i
  unfold sourceKey initialKey key
  rw [(init_loop entry).statePtr]
  have there := caller_region_contains_offset (keyState s) entry.keyValid i.val i.isLt
  exact init_frame entry _ (fun h => entry.separate _ (Or.inl h) (Or.inr (Or.inr (Or.inr there))))

theorem init_count {base sha d authority s} (entry : Entry base sha d s authority) :
    counterWord (run prologue s) = initialCounter s := by
  unfold counterWord initialCounter counter countState
  rw [(init_loop entry).statePtr]
  apply read_word_congr
  intro j hj
  have there := caller_region_contains_offset (countState s) entry.countValid j hj
  exact init_frame entry _ (fun h => entry.separateStackCount _ ⟨h,there⟩)

theorem whole_serial {base sha d authority s} (entry : Entry base sha d s authority) :
    ∃ t, Serial base sha d s authority s (publicTrace base sha s) t ∧ Result s t := by
  let ready := run prologue s
  have loop := init_loop entry
  have beforeFrame (p : Val) (off : ¬(scope base sha s).exclusive p) :
      ready.mem.read p = s.mem.read p := init_frame entry p (fun h => off (Or.inl h))
  have wReady := wrapper_still_loaded entry entry.loaded beforeFrame
  have sReady := sha_still_loaded entry entry.shaLoaded beforeFrame
  obtain ⟨done,runLoop,outcome⟩ := loop_exec entry loop wReady sReady
  have size : remaining ready = (output s).bytes := by
    have left := loop.left
    simpa only [remaining,Nat.add_zero] using left
  have dest : ready.regs.get .rbp = (output s).base := by
    have here := loop.dst
    change ready.regs.get .rbp = (output s).base + 0#64 at here
    rwa [BitVec.add_zero] at here
  have noWrite (p : Val) (outside : ¬(output s).Contains p) (i : Nat) (inside : i < remaining ready) :
      p ≠ ready.regs.get .rbp + BitVec.ofNat 64 i := by
    rw [dest]
    intro h
    apply outside
    rw [h]
    exact caller_region_contains_offset _ entry.outputValid i (size ▸ inside)
  have loopFrame (p : Val) (outsideStack : ¬(privateStack s).Contains p)
      (outsideCount : ¬(countState s).Contains p) (outsideOut : ¬(output s).Contains p) :
      done.mem.read p = s.mem.read p :=
    (outcome.frame p outsideStack outsideCount (noWrite p outsideOut)).trans (init_frame entry p outsideStack)
  have loaded := wrapper_still_loaded entry entry.loaded (fun p off => loopFrame p
    (fun h => off (Or.inl h)) (fun h => off (Or.inr (Or.inl h))) (fun h => off (Or.inr (Or.inr h))))
  have returnWord : done.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    apply read_word_congr
    intro i hi
    have inside : (originalReturn s).Contains (s.regs.get .rsp + BitVec.ofNat 64 i) :=
      caller_region_contains_offset _ entry.returnValid i hi
    have apart := fun h => entry.separate _ h (Or.inr (Or.inr (Or.inl inside)))
    exact loopFrame _ (fun h => apart (Or.inl h)) (fun h => apart (Or.inr (Or.inl h)))
      (fun h => apart (Or.inr (Or.inr h)))
  have sp : done.regs.get .rsp = locals s := outcome.stackAt
  have retCanonical : canonical (done.mem.readSize .q (done.regs.get .rsp + 152#64)) = true := by
    rw [sp,locals_top,returnWord]
    exact entry.returnCanonical
  obtain ⟨after,auditAfter⟩ := restore_path entry outcome.live outcome.forward outcome.pc sp loaded
  obtain ⟨before,auditBefore⟩ := prologue_path entry
  obtain ⟨live,mem,pc,stackFinal,b,bp,c,d,e,f⟩ := restore_regs done outcome.live retCanonical
  refine ⟨restore done,?_,live,?_,?_,?_,?_,?_,?_⟩
  · unfold publicTrace
    rw [← size]
    exact .localRun before auditBefore
      (runLoop.append (by simpa only [List.append_nil] using Serial.localRun after auditAfter (Serial.done _)))
  · rw [pc,sp,locals_top,returnWord]
  · have shifted : locals s + 160#64 = locals s + 152#64 + 8#64 :=
      (BitVec.add_assoc (locals s) 152#64 8#64).symm
    rw [stackFinal,sp,shifted,locals_top]
  · intro i
    have original := (prologue_result s entry.live).2.2.2.2.2.2
    have word : done.mem.readSize .q (locals s + BitVec.ofNat 64 (144-8*i.val)) =
        s.regs.get (savedReg i) := by
      rw [outcome.spill]
      · exact (congrArg (fun m : Mem => m.readSize .q _) original).trans (spill_value s i)
      · have bound := i.isLt; omega
      · omega
    obtain ⟨i,hi⟩ := i
    interval_cases i
    · rw [show savedReg ⟨0,hi⟩ = .rbx from rfl,b,sp]; exact word
    · rw [show savedReg ⟨1,hi⟩ = .rbp from rfl,bp,sp]; exact word
    · rw [show savedReg ⟨2,hi⟩ = .r12 from rfl,c,sp]; exact word
    · rw [show savedReg ⟨3,hi⟩ = .r13 from rfl,d,sp]; exact word
    · rw [show savedReg ⟨4,hi⟩ = .r14 from rfl,e,sp]; exact word
    · rw [show savedReg ⟨5,hi⟩ = .r15 from rfl,f,sp]; exact word
  · have countAddr : counter done = (countState s).base := by simp [counter,countState,outcome.statePtr]
    rw [mem,← countAddr]
    change counterWord done = _
    rw [outcome.countValue,init_count entry,size]
  · intro i inside
    rw [mem,← dest,outcome.bytes i (size.symm ▸ inside),init_key entry,init_count entry]
  · intro p a b c
    rw [mem]
    exact loopFrame p a b c

theorem whole_prefix {base sha d authority s} (entry : Entry base sha d s authority) :
    ∃ t events, Result s t ∧
      ∀ (env : Environment (scope base sha s)) (tick : Nat) (initial : Mem),
        KeepsBorrowed (scope base sha s) s.mem.read initial.read →
        ∃ final, WholeSchedule base sha d env tick {s with mem := initial} events {t with mem := final} ∧
          KeepsBorrowed (scope base sha s) t.mem.read final.read := by
  obtain ⟨t,run,result⟩ := whole_serial entry
  exact ⟨t,publicTrace base sha s,result,run.schedule⟩

end Discv5.Random.X86_64
