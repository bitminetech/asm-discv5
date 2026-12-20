import ImportedProofs.Secp256k1Sign.RecordChangeReadsARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Discv5.Baseline
set_option maxHeartbeats 4000000
set_option maxRecDepth 36000

section Entry
open Discv5.EntrySet.ARM64

private theorem copy_observe_instruction (s : State) (i : Instr) :
    (Discv5.Copy.ARM64.observe s i).instruction = i := by
  unfold Discv5.Copy.ARM64.observe
  split <;> rfl

private theorem own_allowed : ∀ i : Site, allowed instructions[i.val]! = true := by decide
private theorem copy_allowed :
    ∀ i : Fin 12, allowed Discv5.Copy.ARM64.instructions[i.val]! = true := by decide

private theorem copy_preserves {base ret : Address} {s t : State} {events : List Discv5.Copy.ARM64.Observation}
    (run : Discv5.Copy.ARM64.Replay base ret s events t)
    (sites : ∀ e ∈ events, Discv5.Copy.ARM64.AtSite base e) : Reads s.mem t.mem := by
  induction run with
  | done => exact fun _ _ h => h
  | @next s t i events _ _ _ _ ih =>
    obtain ⟨site, _, opcode⟩ := sites (Discv5.Copy.ARM64.observe s i) (List.mem_cons_self ..)
    have op : i = Discv5.Copy.ARM64.instructions[site.val]! := (copy_observe_instruction s i).symm.trans opcode
    have supported : allowed i = true := by rw [op]; exact copy_allowed site
    exact (step_reads _ _ _ supported).trans (ih (fun e h => sites e (List.mem_cons_of_mem _ h)))

private theorem replay_reads {base ret : Address} {s t : State} {events : List Event}
    (run : Replay base ret s events t) (sites : CopySites base events) : Reads s.mem t.mem := by
  induction run with
  | done => exact fun _ _ h => h
  | next site _ _ _ _ _ ih =>
    exact (step_reads _ _ _ (own_allowed site)).trans
      (ih (fun e h => sites e (List.mem_cons_of_mem _ h)))
  | @copy s u t events copied _ _ pc _ native _ ih =>
    have sub : ∀ e ∈ copied, Discv5.Copy.ARM64.AtSite s.pc e := by
      intro e he
      rw [pc]
      exact sites e (List.mem_append_left _ (List.mem_map_of_mem he))
    exact (copy_preserves native.1 sub).trans (ih (fun e h => sites e (List.mem_append_right _ h)))

theorem entry_reads {s t : State} {events : List Event} (entry : Entry s)
    (complete : Completed s t events) : Reads s.mem t.mem := by
  obtain ⟨u,trace,run⟩ := executed _root_.ARM64.discv5_copy.equal entry
  obtain ⟨rfl,rfl⟩ := completed_unique entry run.completed complete
  exact replay_reads complete.1 (run.trace.symm ▸ retirement_copy_sites s _)

end Entry

section Endpoint
open Discv5.SetEndpoint.ARM64

private theorem endpoint_allowed : ∀ i : Site, allowed instructions[i.val]! = true := by decide

private theorem store_reads {base : Address} {s t : State} {steps trace}
    (entry : StoreBE.ARM64.Entry (storeBEPC base) s)
    (link : s.readReg64 .lr = sitePC base 44)
    (run : StoreBE.ARM64.Call (storeBEPC base) s t steps trace) :
    Reads s.mem t.mem := by
  obtain ⟨u,events,_,done,_,mem,_⟩ := complete_store_memory
    (initial := {s with pc := base}) _root_.ARM64.discv5_store_be.equal entry link
  have same := StoreBE.ARM64.retires_first_unique run.retires done.retires
    run.returns done.returns run.first done.first
  rw [same.1,mem]
  exact fun p w ok => Bucket.ARM64.write_bytes_preserves_read _ _ p _ w ok

theorem endpoint_reads {base stop : Address} {s t : State} {events : List Event}
    (run : Replay base stop s events t) : Reads s.mem t.mem := by
  induction run with
  | done => exact fun _ _ h => h
  | next i _ _ _ _ _ ih => exact (step_reads _ _ _ (endpoint_allowed i)).trans ih
  | entrySet _ _ _ _ ready native _ ih => exact (entry_reads ready native).trans ih
  | storeBE _ link ready native _ ih => exact (store_reads ready link native).trans ih

end Endpoint
end Discv5.RecordChange.ARM64
