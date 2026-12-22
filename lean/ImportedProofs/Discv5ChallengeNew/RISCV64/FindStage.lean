import ImportedProofs.Discv5ChallengeNew.RISCV64.FindExit

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}

open Discv5.Reseed.RISCV64 (applyHistory applyHistory_frame applyHistory_system applyHistory_view NativeEffects)

theorem history_effects (m : RegisterMachine) (peers : List (Option (PeerWrite layout ordinary))) :
    NativeEffects m (applyHistory peers m) := by
  induction peers with
  | nil => exact .refl _
  | cons head _ ih => exact ih.trans (peer_native_effects _ head)

structure LookupReturned (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : Placement)
    (linked : LinkedImage) (s : CPU) (initial m : RegisterMachine) (current : CPU)
    (out : RegisterMachine) (t : CPU) (ws : List (Option (PeerWrite layout ordinary))) : Prop where
  native : VirtualState layout out t
  system : SystemRegistersAgree initial out
  ram : RAMFrame ordinary initial out
  resources : StageResources linked s t
  pc : t.pc = wrappedAddress linked + 172#64
  result : t.reg 10 = ((selected s).map (cpuNode s)).getD 0#64
  sp : t.reg 2 = frame s
  saved : ∀ i < 13, savedGpr out i = savedGpr m i
  kept : ∀ a, ¬ (stack m).Contains a → t.mem.read8 a = current.mem.read8 a
  effects : NativeEffects m out
  serial : ∃ last, out = applyHistory ws.reverse last ∧ Completed (lookupBase linked) m last (fullTrace p m (lookupBase linked)) ∧
    RAMFrame layout.owned m last ∧ SystemRegistersAgree m last

theorem find_stage (entry : Entry layout ordinary p linked s initial)
    (platform : FindPlatform linked s p initial ordinary) (images : FindImages linked s)
    (state : VirtualState layout m current) (resources : StageResources linked s current)
    (system : SystemRegistersAgree initial m) (ram : RAMFrame ordinary initial m)
    (args : FindArgs linked s current) (ws : List (Option (PeerWrite layout ordinary)))
    (count : ws.length = (fullTrace p m (lookupBase linked)).length) :
    ∃ out t code, LookupRun layout ordinary (lookupBase linked) m ws code (fullTrace p m (lookupBase linked)) out ∧
      NativePrefix layout ordinary (s.reg 1) m ws code out ∧ ws.length ≤ 133521 ∧
      LookupReturned layout ordinary p linked s initial m current out t ws := by
  obtain ⟨ctx, sp, selectedAt⟩ := find_admission entry platform images state resources system ram args
  obtain ⟨last, code, path, run, post, result, abi, bound⟩ :=
    lookup_run ctx (present_of_view state.regs) ws count
  have kept := lookup_system post.frame.stable.1
  have memory : RAMFrame ordinary m last := platform.backing.symm ▸ post.frame.stable.2
  have pc : last.regs.get? .PC = some (wrappedAddress linked + 172#64) := by
    rw [abi.1]
    have reg := state.regs.gprs 1
    change (m.regs.get? .x1).map id = some (current.reg 1#5) at reg
    simp only [Option.map_id, id_eq] at reg
    have ret : current.reg 1#5 = wrappedAddress linked + 172#64 :=
      args.returnPC.trans (by cases linked <;> rfl)
    rw [link, reg, Option.getD_some, ret]
  obtain ⟨first, second⟩ := lookup_continues entry
  have projected : VirtualState layout last (afterLookup layout last current) := afterLookup_view pc post.live
  refine ⟨_, afterLookup layout last current, code, path, path.prefix first second, bound,
    applyHistory_view ws.reverse projected, (system.trans kept).trans (applyHistory_system _ _),
    (ram.trans memory).trans (applyHistory_frame _ _), lookup_resources entry state sp post.frame resources,
    afterLookup_pc pc, ?_, ?_, ?_, lookup_untouched entry state sp post.frame, ?_, ?_⟩
  · have value := projected.regs.gprs 10
    change (last.regs.get? .x10).map id = some ((afterLookup layout last current).reg 10#5) at value
    rw [Option.map_id, result, selectedAt] at value
    exact (Option.some.inj value).symm
  · exact (afterLookup_stack state abi.2.1 rfl).trans args.sp
  · intro i hi
    rw [show savedGpr (applyHistory ws.reverse last) i = savedGpr last i by
      unfold savedGpr
      simp only [Discv5.Reseed.RISCV64.applyHistory_regs]]
    exact abi.2.2.1 i hi
  · have stable := post.frame.stable.1
    have localEffects : NativeEffects m last := ⟨stable.effects, stable.tags, stable.nondeterminism, stable.cycles⟩
    exact localEffects.trans (history_effects _ _)
  · have grant := find_grant_from_caller entry ctx.entry sp
    have rights := (_root_.RISCV64.discv5_node_find.equal.memorySafety p m last _ _ ctx.entry run).2
    exact ⟨last, rfl, run,
      ⟨fun a outside => rights a (fun written => outside (grant.owned _ written)),
        post.frame.stable.2.present⟩, kept⟩

end Discv5.ChallengeNew.RISCV64
