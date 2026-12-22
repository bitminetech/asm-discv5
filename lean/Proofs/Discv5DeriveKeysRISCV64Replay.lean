import Proofs.Discv5DeriveKeysRISCV64Entry
import ImportedProofs.Discv5ReseedRISCV64.ObservationGrant
import ImportedProofs.Discv5ReseedRISCV64.ObservedLocal
import ImportedProofs.Discv5ReseedRISCV64.WholeEffects

namespace Discv5.DeriveKeys.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState UserDecodeProfile FetchAuthority VirtualData
  WrapperFetchPermission SamePermission PeerWrite PeerPlatform applyPeer NativeEffects fetchGranules)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.LogDistance.RISCV64 (Site Encoding)

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000

structure VirtualLocalAt (linked : LinkLayout) (base : Addr) (s : CPU) (site : Site) (op : Op) : Prop where
  member : site ∈ sites linked
  atPC : s.pc = base + BitVec.ofNat 64 site.offset
  projection : scalarOp site.instr = some op
  even : s.pc.toNat % 2 = 0
  executable : WrapperFetchPermission s
  bits : instructionBits s.mem s.pc = site.encoding.fetchResult
  valid : validOperands op = true
  data : ∀ a ∈ op.accesses s, a.permitted s.mem = true

theorem virtual_local {linked : LinkLayout} {base : Addr} {site : Site} {op : Op}
    {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (atSite : VirtualLocalAt linked base s site op)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (fetch : FetchAuthority layout m s)
    (nextProfile : UserDecodeProfile (setNextPC m (s.advance site.encoding.width).pc))
    (data : VirtualData layout (setNextPC m (s.advance site.encoding.width).pc) s) :
    ∃ out, stepScalar.run m = .ok (some site.instr) out ∧
      VirtualState layout out ((⟨op, site.encoding.width⟩ : Instruction).step s) ∧
      SystemRegistersAgree m out ∧ RAMFrame layout.owned m out ∧ NativeEffects m out := by
  have loaded := Discv5.Reseed.RISCV64.fetchWrapper view profile fetch atSite.even atSite.executable
  have compressed := run_currentlyEnabled_zca m profile.misa
  have parsed : decodeFetched m (instructionBits s.mem s.pc) =
      some (site.encoding.width, .ok site.instr m) := by
    rw [atSite.bits]
    have fromImage := decoded m compressed profile.landing atSite.member
    cases shape : site.encoding <;>
      simpa [shape, Encoding.width, Encoding.decode, Encoding.fetchResult, decodeFetched] using fromImage
  obtain ⟨next,retired,mapped,stable,framed,effects⟩ :=
    Discv5.Reseed.RISCV64.projectedVirtual view atSite.projection atSite.valid atSite.even
      nextProfile data atSite.data
  exact ⟨next,stepScalar_of_fetch loaded parsed compressed retired,mapped,stable,framed,effects⟩


inductive LogicalLocalPath (linked : LinkLayout) (base : Addr) : CPU → List Site → CPU → Prop where
  | nil (s) : LogicalLocalPath linked base s [] s
  | cons {s out site tail op}
      (atSite : VirtualLocalAt linked base s site op)
      (rest : LogicalLocalPath linked base ((⟨op, site.encoding.width⟩ : Instruction).step s) tail out) :
    LogicalLocalPath linked base s (site :: tail) out

inductive ScheduledLocal (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (linked : LinkLayout) (base : Addr) :
    RegisterMachine → List (Option (PeerWrite layout ordinary)) → List Site → List Access → RegisterMachine → Prop where
  | nil (s) : ScheduledLocal layout ordinary linked base s [] [] [] s
  | cons {before next final peer peers site tail remaining s op}
      (projection : VirtualState layout (applyPeer before peer) s)
      (atSite : VirtualLocalAt linked base s site op)
      (fetch : FetchAuthority layout (applyPeer before peer) s)
      (permissions : VirtualData layout
        (setNextPC (applyPeer before peer) (s.advance site.encoding.width).pc) s)
      (retired : stepScalar.run (applyPeer before peer) = .ok (some site.instr) next)
      (ownWrites : RAMFrame layout.owned (applyPeer before peer) next)
      (effects : NativeEffects (applyPeer before peer) next)
      (rest : ScheduledLocal layout ordinary linked base next peers tail remaining final) :
    ScheduledLocal layout ordinary linked base before (peer :: peers) (site :: tail)
      (fetchGranules s.pc site.encoding.width ++ op.accesses s ++ remaining) final

theorem ScheduledLocal.nativeEffects {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkLayout} {base : Addr} {m final : RegisterMachine} {peers code trace}
    (steps : ScheduledLocal layout ordinary linked base m peers code trace final) : NativeEffects m final := by
  induction steps with
  | nil => exact .refl _
  | cons _ _ _ _ _ _ effects _ ih =>
    exact ((Discv5.Reseed.RISCV64.applyPeer_effects _ _).trans effects).trans ih

def wrapperObservations (s : CPU) : List Site → List Access
  | [] => []
  | site :: rest =>
    match scalarOp site.instr with
    | none => []
    | some op => fetchGranules s.pc site.encoding.width ++ op.accesses s ++
      wrapperObservations ((⟨op, site.encoding.width⟩ : Instruction).step s) rest

theorem LogicalLocalPath.scheduled {linked : LinkLayout} {base : Addr} {s out initial : CPU}
    {sites : List Site} (path : LogicalLocalPath linked base s sites out)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m entered : RegisterMachine}
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s) (system : SystemRegistersAgree entered m)
    (permissions : SamePermission initial s) (metadata : RAMFrame ordinary entered m)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = sites.length) :
    ∃ final, ScheduledLocal layout ordinary linked base m peers sites (wrapperObservations s sites) final ∧
      VirtualState layout final out ∧ SystemRegistersAgree m final ∧ RAMFrame ordinary m final := by
  induction path generalizing m peers with
  | nil =>
    cases peers with
    | nil => exact ⟨m,.nil _,view,fun _ _ => rfl,RAMFrame.refl _ _⟩
    | cons => simp at ticks
  | @cons s out site tail op first rest ih =>
    cases peers with
    | nil => simp at ticks
    | cons peer peers =>
      let affected := applyPeer m peer
      have stable := Discv5.Reseed.RISCV64.applyPeer_sys m peer
      have kept := Discv5.Reseed.RISCV64.applyPeer_frame m peer
      have projected := Discv5.Reseed.RISCV64.applyPeer_view view peer
      obtain ⟨fetch,data⟩ := platform.ram affected s (system.trans stable) permissions (metadata.trans kept) projected
      obtain ⟨mid,ran,state,unchanged,frame,effects⟩ := virtual_local first projected
        (platform.native affected (system.trans stable)) fetch
        (platform.native _ ((system.trans stable).trans (SystemRegistersAgree.setNextPC affected _))) (data _)
      have ordinaryWrites := Discv5.Reseed.RISCV64.frame_widen frame platform.ownsOrdinary
      have tailTicks : peers.length = tail.length := by simpa using ticks
      obtain ⟨final,witness,agreement,endSys,endFrame⟩ := ih state
        ((system.trans stable).trans unchanged) (fun p => (permissions p).trans (Discv5.Reseed.RISCV64.step_keeps_permissions _ _ p))
        ((metadata.trans kept).trans ordinaryWrites) peers tailTicks
      simp only [wrapperObservations,first.projection]
      exact ⟨final,.cons projected first fetch (data _) ran frame effects witness,
        agreement,(stable.trans unchanged).trans endSys,(kept.trans ordinaryWrites).trans endFrame⟩

def advanceSite (s : CPU) (site : Site) : CPU :=
  match scalarOp site.instr with
  | some op => (⟨op, site.encoding.width⟩ : Instruction).step s
  | none => s

theorem local_path_of_prefixes {linked : LinkLayout} {base : Addr} {s : CPU} {block : List Site}
    (grant : ∀ before site after, block = before ++ site :: after →
      ∃ op, VirtualLocalAt linked base (before.foldl advanceSite s) site op) :
    LogicalLocalPath linked base s block (block.foldl advanceSite s) := by
  induction block generalizing s with
  | nil => exact .nil s
  | cons site rest ih =>
    obtain ⟨op, head⟩ := grant [] site rest rfl
    have next : advanceSite s site = (⟨op, site.encoding.width⟩ : Instruction).step s := by
      simp [advanceSite, head.projection]
    have tail : ∀ before current after, rest = before ++ current :: after →
        ∃ op', VirtualLocalAt linked base (before.foldl advanceSite (advanceSite s site)) current op' := by
      intro before current after split
      exact grant (site :: before) current after (congrArg (site :: ·) split)
    have ran := ih tail
    rw [next] at ran
    change LogicalLocalPath linked base s (site :: rest) (rest.foldl advanceSite (advanceSite s site))
    rw [next]
    exact .cons head ran

theorem local_path_of_indexed {linked : LinkLayout} {base : Addr} {s : CPU} {block : List Site}
    (grant : ∀ i : Fin block.length,
      ∃ op, VirtualLocalAt linked base ((block.take i.val).foldl advanceSite s) block[i.val] op) :
    LogicalLocalPath linked base s block (block.foldl advanceSite s) := by
  apply local_path_of_prefixes
  intro before site after split
  have fit : before.length < block.length := by
    simp [split]
  have head : block[before.length] = site := by
    subst block
    simp
  have prefixEq : block.take before.length = before := by
    subst block
    simp
  obtain ⟨op, atSite⟩ := grant ⟨before.length, fit⟩
  rw [head, prefixEq] at atSite
  exact ⟨op, atSite⟩

theorem fold_projected_ops {s : CPU} {block : List Site} {operations : List Instruction}
    (listed : block.map (fun site =>
      (scalarOp site.instr).map (fun op => (⟨op, site.encoding.width⟩ : Instruction))) =
        operations.map some) :
    block.foldl advanceSite s = operations.foldl (fun state op => op.step state) s := by
  induction block generalizing s operations with
  | nil =>
    cases operations with
    | nil => rfl
    | cons op tail => simp at listed
  | cons site rest ih =>
    cases operations with
    | nil => simp at listed
    | cons op tail =>
      simp only [List.map_cons, List.cons.injEq] at listed
      obtain ⟨first, remaining⟩ := listed
      have step : advanceSite s site = op.step s := by
        unfold advanceSite
        cases projected : scalarOp site.instr with
        | none => simp [projected] at first
        | some decoded =>
          simp [projected] at first
          exact congrArg (fun ins : Instruction => ins.step s) first
      simp only [List.foldl_cons, step]
      exact ih remaining

open LeanRV64D.Functions
open Discv5.Reseed.RISCV64 (ObservationGranted grantFetches grantData)

theorem observation_within {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    {bytes : Nat} {a : Access} (grant : ObservationGranted layout m s bytes a) :
    a.Within layout.observed := by
  cases a with
  | fetch address width => exact grant.2.observedBytes
  | read address width => exact grant.2.observedBytes
  | write address width => exact grant.2.2.observedBytes

theorem long_instruction_scalar {s : CPU} {encoding : Encoding}
    (bits : instructionBits s.mem s.pc = encoding.fetchResult) (wide : encoding.width ≠ 2) :
    isRVC (s.mem.read16 s.pc) = false := by
  cases encoding with
  | compressed low => simp [Encoding.width] at wide
  | base full =>
    cases h : isRVC (s.mem.read16 s.pc)
    · rfl
    · rw [instructionBits, h, if_pos rfl] at bits
      cases bits

theorem ScheduledLocal.within {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkLayout} {base : Addr} {m final : RegisterMachine} {peers code trace}
    (path : ScheduledLocal layout ordinary linked base m peers code trace final) :
    ∀ a ∈ trace, a.Within layout.observed := by
  induction path with
  | nil => simp
  | @cons before next final peer peers site tail remaining s op _ atSite fetch permissions _ _ _ _ ih =>
    have long := long_instruction_scalar atSite.bits
    intro a member
    rcases List.mem_append.mp member with head | later
    · rcases List.mem_append.mp head with instruction | data
      · exact observation_within (grantFetches fetch atSite.executable atSite.even long _ instruction)
      · exact observation_within (grantData atSite.valid permissions atSite.data _ data)
    · exact ih _ later

theorem observation_disjoint {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {a : Access} (within : a.Within layout.observed) (peer : PeerWrite layout ordinary) :
    a.Within (fun address => layout.backing address ≠ peer.physical) :=
  fun i fit => peer.apart _ (within i fit)

end Discv5.DeriveKeys.RISCV64
