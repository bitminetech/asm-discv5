import ImportedProofs.Discv5HashRISCV64.Public

namespace Discv5.Hash.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open private siteOffset from Proofs.Discv5CopyRISCV64Contract
set_option maxHeartbeats 2400000
set_option maxRecDepth 1000000

theorem ScheduledLocal.deterministic {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkedImage} {base : Addr} {m left right : RegisterMachine} {peers code first second}
    (a : ScheduledLocal layout ordinary linked base m peers code first left)
    (b : ScheduledLocal layout ordinary linked base m peers code second right) : left = right := by
  induction a generalizing right second with
  | nil => cases b; rfl
  | cons _ _ _ _ ran _ _ _ ih =>
    cases b with
    | cons _ _ _ _ other _ _ rest =>
      have same := (EStateM.Result.ok.inj (ran.symm.trans other)).2
      cases same
      exact ih rest

theorem peer_link_deterministic {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m left right : RegisterMachine} {peer : Option (PeerWrite layout ordinary)} {ast}
    (a : PeerLocalPath layout ordinary m [peer] [ast] left)
    (b : PeerLocalPath layout ordinary m [peer] [ast] right) : left = right := by
  cases a with
  | cons first _ rest =>
    cases rest
    cases b with
    | cons last _ tail =>
      cases tail
      exact (EStateM.Result.ok.inj (first.symm.trans last)).2

theorem copy_one_deterministic {base : Addr} {m left right : RegisterMachine} {a b : Discv5.Copy.RISCV64.Access}
    (first : Discv5.Copy.RISCV64.Retires base m [a] left)
    (other : Discv5.Copy.RISCV64.Retires base m [b] right) : left = right := by
  cases first with
  | next site atSite pc _ _ ran _ rest =>
    cases rest
    cases other with
    | next siteB atOther otherPC _ _ otherRan _ otherRest =>
      cases otherRest
      have same := siteOffset atSite atOther (Option.some.inj (pc.symm.trans otherPC))
      cases same
      exact (EStateM.Result.ok.inj (ran.symm.trans otherRan)).2

theorem copy_deterministic {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {base : Addr} {m left right : RegisterMachine} {peers first second}
    (a : ScheduledCopyPath layout ordinary base m peers first left)
    (b : ScheduledCopyPath layout ordinary base m peers second right) : left = right := by
  induction a generalizing right second with
  | nil => cases b; rfl
  | cons copied more ih =>
    cases b with
    | cons other rest =>
      have same := copy_one_deterministic copied other
      cases same
      exact ih rest

theorem sha_deterministic {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {base : Addr} {m left right : RegisterMachine} {peers code more first second}
    (a : ObservedPeerSHAPath layout ordinary base m peers code first left)
    (b : ObservedPeerSHAPath layout ordinary base m peers more second right) : left = right := by
  induction a generalizing right more second with
  | nil => cases b; rfl
  | cons _ _ _ _ _ _ _ ran _ _ _ ih =>
    cases b with
    | cons _ _ _ _ _ _ _ other _ _ rest =>
      have same := (EStateM.Result.ok.inj (ran.symm.trans other)).2
      cases same
      exact ih rest

theorem keccak_deterministic {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {P Q : Addr → Prop} {plan : MemorySchedule P} {otherPlan : MemorySchedule Q}
    {peers : Nat → Option (PeerWrite layout ordinary)}
    {tick count : Nat} {m left right : RegisterMachine} {s t outA outB : CPU} {first second}
    (a : VirtualKeccakTrace layout plan peers tick count m s first left outA)
    (b : VirtualKeccakTrace layout otherPlan peers tick count m t second right outB) : left = right := by
  induction a generalizing right second t outB with
  | nil => cases b; rfl
  | cons _ peerA _ _ _ _ _ _ ran _ _ _ _ _ ih =>
    cases b with
    | cons _ peerB _ _ _ _ _ _ other _ _ _ _ rest =>
      rw [peerA] at ran
      rw [peerB] at other
      have same := (EStateM.Result.ok.inj (ran.symm.trans other)).2
      cases same
      exact ih rest

theorem SetupTrace.deterministic {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkedImage} {s : CPU} {schedule : SetupSchedule layout ordinary linked s}
    {m first second : RegisterMachine}
    (left : SetupTrace layout ordinary linked s schedule m first)
    (right : SetupTrace layout ordinary linked s schedule m second) : first = second := by
  cases left with
  | complete prologue copyLink _ copy _ args selectTrace digestLink _ =>
    cases right with
    | complete prologueB copyLinkB _ copyB _ argsB selectTraceB digestLinkB _ =>
      cases prologue.deterministic prologueB
      cases peer_link_deterministic copyLink copyLinkB
      cases copy_deterministic copy copyB
      cases args.deterministic argsB
      cases selectTrace.deterministic selectTraceB
      exact peer_link_deterministic digestLink digestLinkB

theorem DigestTrace.deterministic {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkedImage} {s a b u v : CPU} {footA footB : ChildFootprint}
    {schedule : HashSchedule layout ordinary linked s} {m first second : RegisterMachine} {events moreEvents}
    (left : DigestTrace layout ordinary linked s schedule a footA m u events first)
    (right : DigestTrace layout ordinary linked s schedule b footB m v moreEvents second) : first = second := by
  cases left with
  | sha selected _ path _ =>
    cases right with
    | sha _ _ other _ => exact sha_deterministic path other
    | keccak _ selectedB _ _ _ _ _ => exact False.elim (selectedB selected)
  | keccak k selected msg path _ _ _ =>
    cases right with
    | sha selectedB _ _ _ => exact False.elim (selected selectedB)
    | keccak other selectedB msgB otherPath _ _ _ =>
      have n : k.message.bytes.size = other.message.bytes.size := by rw [msg,msgB]
      have len : k.code.length = other.code.length := by
        unfold KeccakVirtualCall.code Crypto.Keccak256.RISCV64.callCode
        rw [n]
      exact keccak_deterministic path (len.symm ▸ otherPath)

theorem ReturnedSchedule.deterministic {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkedImage} {kind : Target} {initial : CPU}
    {schedule : TailSchedule layout ordinary linked} {m first second : RegisterMachine}
    (left : ReturnedSchedule layout ordinary linked kind initial schedule m first)
    (right : ReturnedSchedule layout ordinary linked kind initial schedule m second) : first = second := by
  cases left with
  | complete jump restore ret =>
    cases right with
    | complete jumpB restoreB retB =>
      by_cases branch : kind = .sha
      · rw [if_pos branch] at jump jumpB
        cases jump.deterministic jumpB
        cases restore.deterministic restoreB
        exact ret.deterministic retB
      · rw [if_neg branch] at jump jumpB
        cases jump
        cases jumpB
        cases restore.deterministic restoreB
        exact ret.deterministic retB

end Discv5.Hash.RISCV64
