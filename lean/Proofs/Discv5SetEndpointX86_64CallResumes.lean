import Proofs.Discv5SetEndpointX86_64CopySegments

namespace Discv5.SetEndpoint.X86_64
open X86
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000
set_option Elab.async false

theorem entry_site_ne_copy (base : Val) (i : EntrySite) :
    entrySitePC base i ≠ Discv5.EntrySet.X86_64.copyTarget base := by
  intro same
  have difference := congrArg (fun a : Val => a - base) same
  change (base + BitVec.ofNat 64 Discv5.EntrySet.X86_64.offsets[i.val]!) - base =
    (base - 5232#64) - base at difference
  have left : (base + BitVec.ofNat 64 Discv5.EntrySet.X86_64.offsets[i.val]!) - base =
      BitVec.ofNat 64 Discv5.EntrySet.X86_64.offsets[i.val]! := by rw [BitVec.add_comm,BitVec.add_sub_cancel]
  have right : (base - 5232#64) - base = -5232#64 := by
    rw [show base - 5232#64 = base + (-5232#64) from BitVec.sub_eq_add_neg _ _,
      BitVec.add_comm, BitVec.add_sub_cancel]
  rw [left,right] at difference
  have distinct : ∀ i : EntrySite,
      BitVec.ofNat 64 Discv5.EntrySet.X86_64.offsets[i.val]! ≠ -5232#64 := by decide +kernel
  exact distinct i difference

theorem wrapper_site_ne_entry (base : Val) (i : Site) : sitePC base i ≠ entrySetTarget base := by
  intro same
  have difference := congrArg (fun a : Val => a - base) same
  change (base + BitVec.ofNat 64 offsets[i.val]!) - base = (base - 640#64) - base at difference
  have left : (base + BitVec.ofNat 64 offsets[i.val]!) - base = BitVec.ofNat 64 offsets[i.val]! := by
    rw [BitVec.add_comm,BitVec.add_sub_cancel]
  have right : (base - 640#64) - base = -640#64 := by
    rw [show base - 640#64 = base + (-640#64) from BitVec.sub_eq_add_neg _ _,
      BitVec.add_comm, BitVec.add_sub_cancel]
  rw [left,right] at difference
  have distinct : ∀ i : Site, BitVec.ofNat 64 offsets[i.val]! ≠ -640#64 := by decide +kernel
  exact distinct i difference

theorem wrapper_site_ne_store (base : Val) (i : Site) : sitePC base i ≠ storeBETarget base := by
  intro same
  have difference := congrArg (fun a : Val => a - base) same
  change (base + BitVec.ofNat 64 offsets[i.val]!) - base = (base - 5696#64) - base at difference
  have left : (base + BitVec.ofNat 64 offsets[i.val]!) - base = BitVec.ofNat 64 offsets[i.val]! := by
    rw [BitVec.add_comm,BitVec.add_sub_cancel]
  have right : (base - 5696#64) - base = -5696#64 := by
    rw [show base - 5696#64 = base + (-5696#64) from BitVec.sub_eq_add_neg _ _,
      BitVec.add_comm, BitVec.add_sub_cancel]
  rw [left,right] at difference
  have distinct : ∀ i : Site, BitVec.ofNat 64 offsets[i.val]! ≠ -5696#64 := by decide +kernel
  exact distinct i difference

theorem entry_replay_start_live {base stop : Val} {s t : Cpu}
    {events : List Discv5.EntrySet.X86_64.Event}
    (run : Discv5.EntrySet.X86_64.Replay base stop s events t) (finalLive : t.ms = none) :
    s.ms = none := by
  cases run with
  | done => exact finalLive
  | next _ live => exact live
  | @copy state mid final tail copied i site pc link native rest =>
    have far := linked_copy_return_far site pc link
    cases h : native.1 with
    | done =>
      have same := native.2
      rw [← same,BitVec.sub_self] at far
      contradiction
    | next live => exact live

theorem entry_replay_next_site {base stop : Val} {s t : Cpu}
    {events : List Discv5.EntrySet.X86_64.Event}
    (run : Discv5.EntrySet.X86_64.Replay base stop s events t) (finalPC : t.rip = stop)
    (running : s.rip ≠ stop) (notCopy : s.rip ≠ Discv5.EntrySet.X86_64.copyTarget base) :
    ∃ i : EntrySite, s.rip = entrySitePC base i := by
  cases run with
  | done => exact (running finalPC).elim
  | next i _ _ pc => exact ⟨i,pc⟩
  | copy _ _ pc => exact (notCopy pc).elim

theorem entry_site_away_from_return {g : Discv5.EntrySet.X86_64.Grants} {s : Cpu}
    (entry : Discv5.EntrySet.X86_64.Entry g s) (i : EntrySite) :
    entrySitePC s.rip i ≠ Discv5.EntrySet.X86_64.continuation s := by
  intro same
  apply entry.returnOutside (Discv5.EntrySet.X86_64.callerCode s) (by simp [Discv5.EntrySet.X86_64.codeRegions])
  rw [← same]
  exact Discv5.EntrySet.X86_64.site_inside entry i

theorem wrapper_site_away_from_return {g : Grants} {s : Cpu}
    (entry : Entry g s) (i : Site) : sitePC s.rip i ≠ continuation s := by
  intro same
  apply entry.returnOutside (callerCode s) (by simp [codeRegions])
  rw [← same]
  exact site_inside entry i

theorem entry_call_pc {base : Val} {s : Cpu} {i : EntrySite}
    (live : s.ms = none) (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt i) s).ms = none)
    (site : Discv5.EntrySet.X86_64.CopySite i) (atPC : s.rip = entrySitePC base i) :
    (step (Discv5.EntrySet.X86_64.instructionAt i) s).rip = Discv5.EntrySet.X86_64.copyTarget base := by
  rcases site with rfl | rfl | rfl
  · rw [entry_site_pc_50 s live nextLive,atPC]
    change base + 175#64 + BitVec.ofInt 64 (-5407) = base - 5232#64
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  · rw [entry_site_pc_64 s live nextLive,atPC]
    change base + 236#64 + BitVec.ofInt 64 (-5468) = base - 5232#64
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  · rw [entry_site_pc_69 s live nextLive,atPC]
    change base + 256#64 + BitVec.ofInt 64 (-5488) = base - 5232#64
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl

theorem wrapper_call_pc {base : Val} {s : Cpu} {i : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt i) s).ms = none)
    (site : EntryCall i) (atPC : s.rip = sitePC base i) :
    (step (instructionAt i) s).rip = entrySetTarget base := by
  rcases site with rfl | rfl | rfl
  · rw [wrapper_site_pc_18 s live nextLive,atPC]
    change base + 58#64 + BitVec.ofInt 64 (-698) = base - 640#64
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  · rw [wrapper_site_pc_30 s live nextLive,atPC]
    change base + 112#64 + BitVec.ofInt 64 (-752) = base - 640#64
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  · rw [wrapper_site_pc_49 s live nextLive,atPC]
    change base + 190#64 + BitVec.ofInt 64 (-830) = base - 640#64
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl

theorem wrapper_store_pc {base : Val} {s : Cpu}
    (live : s.ms = none) (nextLive : (step (instructionAt 43) s).ms = none)
    (atPC : s.rip = sitePC base 43) :
    (step (instructionAt 43) s).rip = storeBETarget base := by
  rw [wrapper_site_pc_43 s live nextLive,atPC]
  change base + 170#64 + BitVec.ofInt 64 (-5866) = base - 5696#64
  rw [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
theorem entry_child_resume {g : Grants} {initial child finish : Cpu} {i : Site}
    {events : List Discv5.EntrySet.X86_64.Event}
    (site : EntryCall i)
    (link : Discv5.EntrySet.X86_64.continuation child = sitePC initial.rip i + 5#64)
    (ready : Discv5.EntrySet.X86_64.Entry g child)
    (native : Discv5.EntrySet.X86_64.Completed child finish events)
    (childSP : child.regs.rsp = initial.regs.rsp - 80#64) :
    ∃ j : Site, finish.rip = sitePC initial.rip j ∧
      finish.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have abi := _root_.X86_64.discv5_entry_set.equal.abi g child finish events ready native
  rcases site with rfl | rfl | rfl
  · refine ⟨19, ?_, ?_⟩
    · rw [abi.1,link]; change initial.rip + 58#64 + 5#64 = initial.rip + 63#64
      rw [BitVec.add_assoc]; rfl
    · rw [abi.2.2.1,childSP]; change (initial.regs.rsp - 80#64) + 8#64 = initial.regs.rsp - 72#64
      bv_decide
  · refine ⟨31, ?_, ?_⟩
    · rw [abi.1,link]; change initial.rip + 112#64 + 5#64 = initial.rip + 117#64
      rw [BitVec.add_assoc]; rfl
    · rw [abi.2.2.1,childSP]; change (initial.regs.rsp - 80#64) + 8#64 = initial.regs.rsp - 72#64
      bv_decide
  · refine ⟨50, ?_, ?_⟩
    · rw [abi.1,link]; change initial.rip + 190#64 + 5#64 = initial.rip + 195#64
      rw [BitVec.add_assoc]; rfl
    · rw [abi.2.2.1,childSP]; change (initial.regs.rsp - 80#64) + 8#64 = initial.regs.rsp - 72#64
      bv_decide

theorem store_child_resume {initial child finish : Cpu}
    {events : List Discv5.StoreBE.X86_64.Observation}
    (link : child.mem.readSize .q child.regs.rsp = sitePC initial.rip 43 + 5#64)
    (ready : Discv5.StoreBE.X86_64.Entry (storeBETarget initial.rip) child)
    (native : Discv5.StoreBE.X86_64.Call (storeBETarget initial.rip) child finish events)
    (childSP : child.regs.rsp = initial.regs.rsp - 80#64) :
    finish.rip = sitePC initial.rip 44 ∧
      finish.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth 44) := by
  have abi := _root_.X86_64.discv5_store_be.equal.abi (storeBETarget initial.rip) child finish events ready native
  constructor
  · rw [abi.2.2.2,link]; change initial.rip + 170#64 + 5#64 = initial.rip + 175#64
    rw [BitVec.add_assoc]; rfl
  · rw [abi.2.2.1,childSP]; change (initial.regs.rsp - 80#64) + 8#64 = initial.regs.rsp - 72#64
    bv_decide

end Discv5.SetEndpoint.X86_64
