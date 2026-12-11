import ImportedProofs.Discv5HashRISCV64.CompleteTail

namespace Discv5.Hash.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
set_option maxHeartbeats 700000
set_option maxRecDepth 1000000

structure TailSchedule (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkedImage) where
  resume : Option (PeerWrite layout ordinary)
  restore : List (Option (PeerWrite layout ordinary))
  restoreLength : restore.length = (restoreBlock linked).length
  ret : Option (PeerWrite layout ordinary)

inductive ReturnedSchedule (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkedImage)
    (kind : Target) (initial : CPU) (schedule : TailSchedule layout ordinary linked) :
    RegisterMachine → RegisterMachine → Prop where
  | complete {m ready mid final}
    (jump : if kind = .sha then ScheduledLocal layout ordinary linked (wrappedAddress linked) m [schedule.resume]
      [siteAt linked 29] (resumeObservation linked .sha) ready else ready = m)
    (restores : ScheduledLocal layout ordinary linked (wrappedAddress linked) ready schedule.restore (restoreBlock linked)
      (restoreObservation linked initial) mid)
    (ret : ScheduledLocal layout ordinary linked (wrappedAddress linked) mid [schedule.ret] [siteAt linked 45]
      (retObservation linked) final) :
    ReturnedSchedule layout ordinary linked kind initial schedule m final

theorem finish_hash {linked : LinkedImage} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {initial child raw : CPU} {entered m : RegisterMachine} {kind : Target}
    {footprint : ChildFootprint} {expected : Nat × Crypto.Reference.Digest}
    (branch : kind = .sha ∨ kind = .keccak) (platform : PeerPlatform layout ordinary entered initial)
    (input : VirtualState layout m raw) (system : SystemRegistersAgree entered m) (metadata : RAMFrame ordinary entered m)
    (permissions : SamePermission initial child) (executable : initial.mem.canExec (wrappedAddress linked) 104 = true)
    (geometry : PrefixGeometry initial) (returnEven : (initial.reg 1).toNat % 2 = 0)
    (link : child.reg 1 = resumePC linked kind)
    (stack : child.reg 2 = wrapperFrame initial) (output : child.reg 11 = initial.reg 12)
    (live : OuterLive linked initial child footprint) (answer : ChildResult child raw footprint expected)
    (schedule : TailSchedule layout ordinary linked) :
    let out := restored linked (restoreEntrance kind raw)
    ∃ final, ReturnedSchedule layout ordinary linked kind initial schedule m final ∧
      VirtualState layout final out ∧ SystemRegistersAgree entered final ∧ RAMFrame ordinary entered final ∧
      HashReturn initial out expected ∧
      (∀ a, ¬footprint.stack.Contains a → ¬footprint.output.Contains a → out.mem.cells a = child.mem.cells a) := by
  obtain ⟨ready,mid,final,jump,path,ret,done,stable,framed,result,mem⟩ :=
    hash_tail_run branch platform input system metadata permissions executable geometry returnEven link stack output
      live answer schedule.resume schedule.restore schedule.restoreLength schedule.ret
  exact ⟨final,.complete jump path ret,done,stable,framed,result,
    fun a outside digest => by rw [mem]; exact answer.keeps a outside digest⟩

end Discv5.Hash.RISCV64
