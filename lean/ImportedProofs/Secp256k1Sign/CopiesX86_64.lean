import ImportedProofs.Secp256k1Sign.CopyRunX86_64

namespace Discv5.IDSign.X86_64
open Discv5.IDVerify.X86_64 (PayloadPart copySetup copy_setup_effect digestSetup digest_setup_effect)
open Discv5.IDVerify.X86_64 (CopyAccess CopySchedule)


open X86
open Crypto.Baseline (Authority BorrowScope KeepsBorrowed)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.X86_64 (DataByte Environment)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Copy.X86_64 (Entry Grants Observation Completed continuation code source stack)

def Piece.callTrace (part : Piece) (layout : LinkLayout) (s : Cpu) :=
  let ready := execute part.setup s
  parentTrace part.setup s ++
    [(ready.rip, part.edge.branch layout, [⟨true, ready.regs.get .rsp - 8#64, 8⟩])]

structure CopyEntry (layout : LinkLayout) (base : Val) (authority : Authority) (outer : BorrowScope)
    (part : Piece) (s : Cpu) (grants : Grants) : Prop where
  loaded : loaded (chunks layout) base s
  setupData : DataGrants authority part.setup s
  spill : ∀ p, DataByte ⟨true, (execute part.setup s).regs.get .rsp - 8#64, 8⟩ p →
    canonical p = true ∧ authority.writable p
  target : canonical (base + BitVec.ofInt 64 (part.edge.destinationOffset layout)) = true
  sourceApart : let ready := execute part.setup s
    ∀ i < ready.regs.rdx.toNat, ∀ j < 8,
      ready.regs.rsi + BitVec.ofNat 64 i ≠ ready.regs.rsp - 8#64 + BitVec.ofNat 64 j
  admitted : Entry grants (part.edge.enter layout base (execute part.setup s))
  held : let child := part.edge.enter layout base (execute part.setup s)
    ∀ p, (code child).Contains p ∨ (source child).Contains p ∨ (stack child).Contains p ∨
      (Discv5.Copy.X86_64.destination child).Contains p → outer.protected p

  writeScoped : ∀ p, grants.writable p → outer.exclusive p

structure CopyStage {outer : BorrowScope} (env : Environment outer) (base : Val) (layout : LinkLayout)
    (authority : Authority) (part : Piece) (tick next : Nat) (s out : Cpu) : Prop where
  executed :
    let ready := execute part.setup s
    let child := part.edge.enter layout base ready
    ∃ m : Mem, ∃ events : List Observation,
      LinkedSchedule (family base layout) authority env tick s (part.callTrace layout s) {child with mem := m} ∧
      CopySchedule env child.rip (continuation child) (tick + (part.callTrace layout s).length)
        {child with mem := m} events out ∧ next = tick + (part.callTrace layout s).length + events.length ∧
      events.length = ready.regs.rdx.toNat + 4 ∧ (∀ e ∈ events, CopyAccess outer e) ∧
      (∃ grants serial, Entry grants child ∧ Completed child serial events)
  result : CopyResult part base (execute part.setup s) out
  frame : let ready := execute part.setup s
    let child := part.edge.enter layout base ready
    ∀ p, outer.protected p → ¬(Discv5.Copy.X86_64.destination child).Contains p →
      (∀ i < 8, p ≠ ready.regs.rsp - 8#64 + BitVec.ofNat 64 i) → out.mem.read p = ready.mem.read p

private theorem perform_copy {outer : BorrowScope} {env : Environment outer} {base : Val} {layout : LinkLayout}
    {authority : Authority} {part : Piece} {s : Cpu} {tick : Nat} {grants : Grants}
    (image : CodeAuthority (chunks layout) base authority) (rights : ScopedAuthority outer authority)
    (held : ∀ i < Crypto.Keccak256.byteLength (chunks layout), outer.protected (base + BitVec.ofNat 64 i))
    (pc : s.rip = base + BitVec.ofNat 64 part.setupOffset) (live : s.ms = none)
    (admitted : CopyEntry layout base authority outer part s grants) :
    ∃ next out, CopyStage env base layout authority part tick next s out := by
  obtain ⟨m, out, events, prefixRun, copied, result, size, frame, access, serial⟩ :=
    part.run_scheduled pc live admitted.loaded image rights held admitted.setupData admitted.spill admitted.target
      admitted.sourceApart admitted.admitted admitted.held admitted.writeScoped env tick s.mem (KeepsBorrowed.refl _ _)
  have sameState : ({s with mem := s.mem} : Cpu) = s := by cases s; rfl
  rw [sameState] at prefixRun
  obtain ⟨serialOut, complete⟩ := serial
  exact ⟨tick + (part.callTrace layout s).length + events.length, out,
    ⟨m, events, prefixRun, copied, rfl, size, access, ⟨grants, serialOut, admitted.admitted, complete⟩⟩, result, frame⟩

inductive CopyPrefix {outer : BorrowScope} (env : Environment outer) (base : Val) (layout : LinkLayout)
    (authority : Authority) (start : Nat) (initial : Cpu) : Piece → Nat → Cpu → Prop where
  | start : CopyPrefix env base layout authority start initial .domain start initial
  | challenge {tick s} :
      CopyStage env base layout authority .domain start tick initial s →
      CopyPrefix env base layout authority start initial .challenge tick s
  | ephemeral {tick next s t} :
      CopyPrefix env base layout authority start initial .challenge tick s →
      CopyStage env base layout authority .challenge tick next s t →
      CopyPrefix env base layout authority start initial .ephemeral next t
  | destination {tick next s t} :
      CopyPrefix env base layout authority start initial .ephemeral tick s →
      CopyStage env base layout authority .ephemeral tick next s t →
      CopyPrefix env base layout authority start initial .destination next t

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem copies_from_entry {outer : BorrowScope} {env : Environment outer} {base : Val} {layout : LinkLayout}
    {authority : Authority} {initial : Cpu} {tick : Nat}
    (pc : initial.rip = base) (live : initial.ms = none)
    (image : CodeAuthority (chunks layout) base authority) (rights : ScopedAuthority outer authority)
    (held : ∀ i < Crypto.Keccak256.byteLength (chunks layout), outer.protected (base + BitVec.ofNat 64 i))
    (authorize : ∀ part atTick s, CopyPrefix env base layout authority tick initial part atTick s →
      ∃ g, CopyEntry layout base authority outer part s g) :
    ∃ td tc te tf domain challenge ephemeral destination,
      CopyStage env base layout authority .domain tick td initial domain ∧
      CopyStage env base layout authority .challenge td tc domain challenge ∧
      CopyStage env base layout authority .ephemeral tc te challenge ephemeral ∧
      CopyStage env base layout authority .destination te tf ephemeral destination ∧
      CopySequence base initial domain challenge ephemeral destination := by
  have start : initial.rip = base + BitVec.ofNat 64 (Piece.setupOffset .domain) := by
    rw [pc]
    exact (BitVec.add_zero base).symm
  obtain ⟨g, entry⟩ := authorize .domain _ _ .start
  obtain ⟨td, domain, first⟩ := perform_copy image rights held start live entry
  have firstPrefix := CopyPrefix.challenge first
  obtain ⟨g, entry⟩ := authorize .challenge _ _ firstPrefix
  obtain ⟨tc, challenge, second⟩ := perform_copy image rights held first.result.pc first.result.live entry
  have secondPrefix := firstPrefix.ephemeral second
  obtain ⟨g, entry⟩ := authorize .ephemeral _ _ secondPrefix
  obtain ⟨te, ephemeral, third⟩ := perform_copy image rights held second.result.pc second.result.live entry
  have thirdPrefix := secondPrefix.destination third
  obtain ⟨g, entry⟩ := authorize .destination _ _ thirdPrefix
  obtain ⟨tf, destination, fourth⟩ := perform_copy image rights held third.result.pc third.result.live entry
  exact ⟨td, tc, te, tf, domain, challenge, ephemeral, destination, first, second, third, fourth,
    first.result, second.result, third.result, fourth.result⟩

end Discv5.IDSign.X86_64
