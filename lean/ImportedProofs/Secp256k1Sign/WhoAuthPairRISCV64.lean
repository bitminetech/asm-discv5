import ImportedProofs.Secp256k1Sign.WhoChecksRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)

set_option maxRecDepth 54000
set_option maxHeartbeats 4400000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z : RegisterMachine} {s t : CPU} {i k : Input}
    {xs : List RequestFind.RISCV64.Access}


open Discv5.PacketEncode.RISCV64 (translation)
open Discv5.RecordChange.RISCV64 (projection)

variable {j : Nat} {side : Party} {u : CPU} {pt qt : Vector UInt8 33}
    {a b : PartySpace} {ev : List Copy.RISCV64.Access}
    {other : TranslatedMemory} {memory} {d : Runtime other memory}
    {m' n' z' : RegisterMachine}

open Discv5.SendMessage (Within)
open Discv5.DeriveKeys.RISCV64 (Completed)
variable {v : CPU} {l : LinkLayout}


open Discv5.SendMessage (offset_within)
open Discv5.IDSign.RISCV64 (Invocation)


open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.SendMessage (Changes)
attribute [local irreducible] publicKey ephemeral IDSign.reference DeriveKeys.reference
variable {keys : SessionKeys}


variable {program : IDSign.RISCV64.LinkLayout} {c : Invocation program}


open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {e : c.Environment} {tick steps : Nat} {trace : List Access}
    {keys' : SessionKeys} {c' : Invocation program} {u' t' : CPU}

structure SignRun (r : Runtime layout ordinary) (i : Input) (j : Nat) (pt : Vector UInt8 33)
    (keys : SessionKeys) (c : Invocation program) (e : c.Environment) (tick : Nat) (u t : CPU)
    (trace : List Access) (steps : Nat) (m n : RegisterMachine) : Prop where
  start : SignStart r i j pt keys c u t
  run : ∃ v, c.Scheduled e tick trace steps m v
  back : Running r m (projection layout m t)
  pc : (projection layout m t).pc = r.initial.pc + 214
  tested : r.localRun 69 m (projection layout m t) .signed n
  live : Running r n (signedTest.step (projection layout m t))
  result : AfterSign r.initial i j pt keys (signedTest.step (projection layout m t))

theorem Running.test_signed (h : Running r m s) (ip : s.pc = r.initial.pc + 214) :
    ∃ n, r.localRun 69 m s .signed n ∧ Running r n (signedTest.step s) := by
  have access : ∀ a ∈ Segment.signed.operands s, a.permitted s.mem = true := by
    intro a ha
    exact False.elim (List.not_mem_nil ha)
  have step := h.block 69 .signed ip access
  simpa only [Segment.ops,applyArgs,List.foldl_cons,List.foldl_nil] using step

theorem SignStart.advance (h : SignStart r i j pt keys c u t)
    (run : c.Scheduled e tick trace steps m v) :
    ∃ n, SignRun r i j pt keys c e tick u t trace steps m n := by
  obtain ⟨view,sys,frame,post⟩ := run.1.post
  obtain ⟨back,across⟩ := h.live.resume_window h.view c.resources.copies.view view sys frame
    run.1.effects post.abi.gp post.abi.tp
  have ip := post.abi.continuation.trans h.site.call.back
  have pc := across.pc.trans ip
  obtain ⟨n,step,live⟩ := back.test_signed pc
  exact ⟨n,h,⟨v,run⟩,back,pc,step,live,(across.signed ip).after_sign (h.site.advance h.access run)⟩

theorem SignStart.pair (h : SignStart r i j pt keys c u t)
    (h' : SignStart d k j qt keys' c' u' t') (same : Common r d) (pub : SigningPublic i k)
    (one : c.Environment) (two : c'.Environment) (x y : Nat) :
    ∃ trace steps m n m' n', SignRun r i j pt keys c one x u t trace steps m n ∧
      SignRun d k j qt keys' c' two y u' t' trace steps m' n' ∧
      invokeEvents r .sign u = invokeEvents d .sign u' ∧
      wrapperObservations (projection layout m t) (block r.link (.test .signed)) =
        wrapperObservations (projection other m' t') (block d.link (.test .signed)) ∧
      (signedTest.step (projection layout m t)).pc = (signedTest.step (projection other m' t')).pc := by
  have a := h.site
  have b := h'.site
  have ok : (DeriveKeys.reference (derivation i j)).isSome = true := by rw [a.derived];rfl
  obtain ⟨m,m',v,v',tr,cost,first,second⟩ := Sign.pair (c := c) (d := c')
    (by rw [a.call.pc,b.call.pc,same.link,same.pc])
    (by rw [a.call.stack,b.call.stack,frameSP,frameSP,same.stack])
    a.call.args b.call.args pub a.before.wait a.before.key b.before.key ok one two x y
  obtain ⟨n,left⟩ := h.advance first
  obtain ⟨n',right⟩ := h'.advance second
  have pc := left.pc.trans ((congrArg (· + 214) same.pc).trans right.pc.symm)
  refine ⟨tr,cost,m,n,m',n',left,right,plain_sign.events same ?_,?_,?_⟩
  · rw [a.ip,b.ip,same.pc]
  · rw [same.link]
    exact Segment.public .signed d.link pc trivial
  · rw [left.result.pc,right.result.pc,same.pc,
      pub.signed j a.before.wait pt qt a.before.key b.before.key ok]

end Discv5.OnWhoareyou.RISCV64
