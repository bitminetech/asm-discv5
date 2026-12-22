import ImportedProofs.Secp256k1Sign.WhoKdfViewRISCV64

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

open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (NativeEffects)
open Discv5.RecordChange.RISCV64 (Projected)
open Discv5.DeriveKeys.RISCV64 (World Invocation Live)
open Crypto.ARM64.Imported (caller_region_contains_offset)

attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference
variable {child : TranslatedMemory} {v : CPU} {l : LinkLayout}

open Discv5.DeriveKeys.RISCV64 (Log)
variable {program : DeriveKeys.RISCV64.LinkLayout} {c c' : Invocation program}
    {env : c.Environment} {tick : Nat} {log : Log}

structure KdfState (r : Runtime layout ordinary) (i : Input) (j : Nat)
    (pt : Vector UInt8 33) (s : CPU) (m : RegisterMachine) : Prop where
  live : Running r m s
  key : publicKey (ephemeral i) = some pt
  wait : waiting i = some j
  kept : Intact r.initial i s
  active : Active r.initial i j s
  pc : s.pc = r.initial.pc + 182
  used : Consumed i s.mem
  result : Derived i j s.mem (s.reg 10)
  data : SignData i j pt s.mem

theorem KdfStart.resume (h : KdfStart r i j pt c s)
    (run : Derive.Returned c env tick i j m t log) :
    KdfState r i j pt (projection layout m s) m := by
  obtain ⟨live,across⟩ := h.live.resume_window h.access.view c.world.entry run.live.view
    run.live.system run.live.frame run.recorded.1.effects run.result.gp run.result.tp
  have valid := h.intact.valid
  have sub := h.access.stack
  have kept := h.intact.derive h.call h.wait run.result h.free sub
  obtain ⟨active,ip,used,result,data⟩ := h.call.leave h.data run.result valid sub
  have cover := fun q hit => across.mem q (.inl hit)
  exact ⟨live,h.key,h.wait,across.intact kept,across.active active,across.pc.trans ip,
    used.keep valid cover,across.derived (loan valid h.wait) result,data.keep valid h.wait cover⟩

theorem KdfState.after (h : KdfState r i j pt s m) :
    AfterDerive r.initial i j pt (derivedTest.step s) := by
  have ok : s.reg 10#5 = 0#64 ↔ (DeriveKeys.reference (derivation i j)).isSome = true :=
    h.result.valid
  rw [derived_check s r.initial.pc h.pc,if_congr ok rfl rfl]
  have a := h.active
  exact ⟨h.key,h.wait,⟨h.kept.valid,h.kept.queue,h.kept.saved⟩,
    ⟨a.stack,a.slot,a.state,a.challenge,a.work⟩,rfl,h.used,h.result,h.data⟩

structure KdfRun (r : Runtime layout ordinary) (i : Input) (j : Nat) (pt : Vector UInt8 33)
    (c : Invocation program) (env : c.Environment) (tick : Nat) (s : CPU)
    (log : Log) (m n : RegisterMachine) : Prop where
  start : KdfStart r i j pt c s
  run : ∃ t, Derive.Returned c env tick i j m t log
  back : KdfState r i j pt (projection layout m s) m
  tested : r.localRun 59 m (projection layout m s) .derived n
  live : Running r n (derivedTest.step (projection layout m s))
  result : AfterDerive r.initial i j pt (derivedTest.step (projection layout m s))

theorem KdfState.test (back : KdfState r i j pt s m) :
    ∃ n, r.localRun 59 m s .derived n ∧ Running r n (derivedTest.step s) := by
  have ip : s.pc = r.initial.pc + BitVec.ofNat 64 (offset Segment.derived.part) := back.pc
  have access : ∀ a ∈ Segment.derived.operands s, a.permitted s.mem = true := by
    intro a ha
    exact False.elim (List.not_mem_nil ha)
  have step := back.live.block 59 .derived ip access
  simpa only [Segment.ops,applyArgs,List.foldl_cons,List.foldl_nil] using step

theorem KdfStart.advance (h : KdfStart r i j pt c s)
    (run : Derive.Returned c env tick i j m t log) :
    ∃ n, KdfRun r i j pt c env tick s log m n := by
  have back := h.resume run
  obtain ⟨n,step,live⟩ := back.test
  exact ⟨n,h,⟨t,run⟩,back,step,live,back.after⟩

theorem KdfStart.pair (x : KdfStart r i j pt c s) (y : KdfStart d k j qt c' t)
    (same : Common r d) (pub : HandshakePublic i k)
    (e : c.Environment) (f : c'.Environment) (one two : Nat) :
    ∃ log m n m' n', KdfRun r i j pt c e one s log m n ∧ KdfRun d k j qt c' f two t log m' n' ∧
      log.steps ≤ DeriveKeys.RISCV64.limit ∧
      wrapperObservations (projection layout m s) (block r.link (.test .derived)) =
        wrapperObservations (projection other m' t) (block d.link (.test .derived)) ∧
      (derivedTest.step (projection layout m s)).pc = (derivedTest.step (projection other m' t)).pc := by
  have rhs := y.call
  rw [← same.link] at rhs
  have cpu := x.call.together rhs same.pc (by rw [frameSP,frameSP,same.stack])
  have good : (publicKey (ephemeral i)).isSome = true := by rw [x.key];rfl
  obtain ⟨log,m,u,m',v,first,second,bound⟩ :=
    Derive.pair (c := c) (d := c') (x.call.args x.data) (y.call.args y.data) cpu pub x.wait good e f one two
  obtain ⟨n,left⟩ := x.advance first
  obtain ⟨n',right⟩ := y.advance second
  have pc := left.back.pc.trans ((congrArg (· + 182) same.pc).trans right.back.pc.symm)
  refine ⟨log,m,n,m',n',left,right,bound,?_,?_⟩
  · rw [same.link]
    exact Segment.public .derived d.link pc trivial
  · rw [left.result.pc,right.result.pc,same.pc,pub.derived j x.wait good]

end Discv5.OnWhoareyou.RISCV64
