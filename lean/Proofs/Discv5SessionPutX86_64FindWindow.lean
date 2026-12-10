import Proofs.Discv5SessionPutX86_64ScanPC
namespace Discv5.SessionFind.X86_64
open X86 Discv5.Baseline
open Discv5.SessionPut.X86_64 (Classified StackWindowEvent StackAdjustment)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem find_fetched_shape {base : Address} {s : Cpu} {i : Instr}
    (own : ImageLoaded base s.mem) (callee : Discv5.Model.ByteEqual.X86_64.ImageLoaded (target base) s.mem)
    (fetched : fetch base s = some i) :
    Classified i ∧ Discv5.SessionPut.X86_64.observe s i = observe s i ∧ (observe s i).pc = s.rip := by
  unfold fetch at fetched
  dsimp only at fetched
  split at fetched
  next inside =>
    split at fetched
    next member =>
      rw [own] at fetched
      have found := Discv5.SessionPut.X86_64.find_decode_member member fetched
      exact ⟨Or.inr (Or.inl found), Discv5.SessionPut.X86_64.find_observer_agrees s i found,
        (Discv5.SessionPut.X86_64.find_member_shape s i found).1⟩
    next => contradiction
  next outside =>
    have original := fetched
    unfold Discv5.Model.ByteEqual.X86_64.fetch at fetched
    cases atSite : Discv5.Model.ByteEqual.X86_64.siteAt (s.rip - target base).toNat with
    | none => rw [atSite] at fetched; contradiction
    | some site =>
      have off := List.find?_some atSite
      simp only [beq_iff_eq] at off
      have atPC : s.rip = Discv5.Model.ByteEqual.X86_64.sitePC (target base) site := by
        unfold Discv5.Model.ByteEqual.X86_64.sitePC
        rw [off, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have actual := Discv5.Model.ByteEqual.X86_64.fetch_instruction callee site atPC
      have same : i = Discv5.Model.ByteEqual.X86_64.instructions[site.val]! := Option.some.inj (original.symm.trans actual)
      subst i
      have listed : Discv5.Model.ByteEqual.X86_64.instructions[site.val]! ∈ Discv5.Model.ByteEqual.X86_64.instructions := by
        rw [getElem!_pos Discv5.Model.ByteEqual.X86_64.instructions site.val site.isLt]
        exact List.getElem_mem site.isLt
      exact ⟨Or.inr (Or.inr (Or.inl listed)), Discv5.SessionPut.X86_64.equal_observer_agrees s _ listed,
        (Discv5.SessionPut.X86_64.equal_member_shape s _ listed).1⟩

theorem scan_replay_window {base stop high low : Address} {origin s t : Cpu} {events : List Access}
    (run : Replay base stop s events t) (clear : s.flags.df = false)
    (start : s.regs.rsp = high ∨ s.regs.rsp = low) (adjacent : low + 8#64 = high)
    (window : ∀ e ∈ events, StackWindowEvent high low e)
    (pcs : ∀ e ∈ events, ScanPC origin e) (originBase : origin.rip = base)
    (images : ∀ u prior, Replay base stop s prior u → prior.length ≤ events.length →
      ImageLoaded base u.mem ∧ Discv5.Model.ByteEqual.X86_64.ImageLoaded (target base) u.mem) :
    t.regs.rsp = high ∨ t.regs.rsp = low := by
  induction run with
  | done => exact start
  | @next u v i tail live away fetched rest ih =>
    obtain ⟨own, callee⟩ := images u [] (.done _) (by simp)
    obtain ⟨classified, observer, pc⟩ := find_fetched_shape own callee fetched
    have e := window _ (List.mem_cons_self ..)
    have pcSafe := pcs _ (List.mem_cons_self ..)
    have noAdj : ¬StackAdjustment i := by
      intro adjust
      rcases fetch_adjust_pc own callee fetched adjust with at6 | at33
      · apply pcSafe.1
        simpa [pc, originBase] using at6
      · apply pcSafe.2
        simpa [pc, originBase] using at33
    have next : (step i u).regs.rsp = high ∨ (step i u).regs.rsp = low := by
      cases action : Discv5.SessionPut.X86_64.stackChanging i with
      | false =>
        have stable := Discv5.SessionPut.X86_64.classified_quiet_stack u live clear classified action
        rw [stable]; exact start
      | true =>
        rcases Discv5.SessionPut.X86_64.classified_stack_effect u classified action with same | ⟨write, value⟩ | ⟨read, value⟩ | adjust
        · rw [same]; exact start
        · rw [observer] at write
          exact Or.inr (value.trans (e.1 _ write))
        · rw [observer] at read
          rcases start with highSP | lowSP
          · exact (e.2 (by rw [← highSP]; exact read)).elim
          · exact Or.inl (by rw [value, lowSP, adjacent])
        · exact (noAdj adjust).elim
    have ambient := Discv5.SessionPut.X86_64.classified_step_ambient u i live clear classified
    have nextClear : (step i u).flags.df = false := by
      have same := congrArg (fun x => x.2.2.2.2.2.1) ambient
      exact same.trans clear
    have laterImages : ∀ v prior, Replay base stop (step i u) prior v → prior.length ≤ tail.length →
        ImageLoaded base v.mem ∧ Discv5.Model.ByteEqual.X86_64.ImageLoaded (target base) v.mem := by
      intro v prior path bound
      exact images v (observe u i :: prior) (.next live away fetched path) (by simpa using bound)
    exact ih nextClear next (fun e he => window e (List.mem_cons_of_mem _ he))
      (fun e he => pcs e (List.mem_cons_of_mem _ he)) laterImages
end Discv5.SessionFind.X86_64
