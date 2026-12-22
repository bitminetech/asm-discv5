import ImportedProofs.Secp256k1Sign.RecordChangeSettleRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
open LeanRV64D Crypto.RISCV64
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {layout : TranslatedMemory} {p : Placement} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Discv5.Reseed.RISCV64 (VirtualState NativeEffects)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Crypto.RISCV64.SailPort
variable {parent : Address} {s : CPU}

variable {t w : CPU} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry} {b : Bucket.RISCV64.Placement} {m n k out : RegisterMachine}

variable {u z v : CPU} {more also : Address → Prop}
    {a child : NestedBuild l layout p (Change.next x req.writes)}

open Crypto.Baseline (BorrowScope)
variable {r : Runtime layout p.ordinary} {scope : BorrowScope}

open Discv5.Copy.RISCV64 (virtualMemory LinuxBoundary codeRegion)
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
variable {buffer : Address} {actual : Nat} {key alt : Fn} {stack : Address → Prop}

variable {e : a.Environment} {tick : Nat} {snapshot : List Copy.RISCV64.Access}
    {y : CPU} {last : RegisterMachine} {tr : List Access}

structure Emitting
    (res : ReturnResources r b m n t x req sk key live keep buffer actual capacity used snapshot)
    (k : RegisterMachine) (y : CPU)
    (pub : Publication b (r.initial.pc + relative .emit) actual k) : Prop where
  issued : Issued b (r.initial.pc + relative .emit) actual r.initial k x req sk key buffer used pub
  prior : Retained res.provision.stackFrame t.mem.read8 (publishCall r.initial.pc y).mem.read8
  off : ∀ q, res.provision.stackFrame q → untouched b k q

theorem AtBuild.emitting
    (h : AtBuild r.initial t w x req a live keep)
    (run : SignedRun r.initial w x req a capacity used e tick y last tr)
    (res : ReturnResources r b m n t x req a.key key live keep buffer actual capacity used snapshot)
    (cpu : Running r k (publishCall r.initial.pc y))
    (ok : route x req a.key = .published) :
    ∃ pub, Emitting res k y pub := by
  let d := res.provision
  have ram : RAMFrame b.ordinary r.entered k := by rw [d.sameRAM];exact cpu.ram
  obtain ⟨pub,issued,prior,off⟩ := h.issue run d.assets cpu.mapped cpu.system ram ok res.val
  exact ⟨pub,issued,prior,off⟩

theorem AtBuild.emitted {events}
    (h : AtBuild r.initial t w x req a live keep)
    (run : SignedRun r.initial w x req a capacity used e tick y last tr)
    (res : ReturnResources r b m n t x req a.key key live keep buffer actual capacity used snapshot)
    (cpu : Running r k (publishCall r.initial.pc y))
    (ok : route x req a.key = .published)
    (path : SuccessRun r (tick + budget l (Change.next x req.writes)) last k (RecordBuild.RISCV64.exitState y))
    {pub : Publication b (r.initial.pc + relative .emit) actual k}
    (call : Emitting res k y pub)
    (emitted : pub.Done out events) :
    ∃ final v states,
      Settled r b t w y last (tick + budget l (Change.next x req.writes)) x req a.key key
        buffer actual capacity used final v states (.inr events) ∧
      Retained (fun q => res.provision.backup q ∧ res.provision.stackFrame q)
        t.mem.read8 (returnedState v).mem.read8 := by
  let d := res.provision
  have endState := d.emit_native cpu call.off emitted
  have post := call.issued.deliver emitted cpu.mapped endState.mapped d.assets.physical
    d.partLoan.visible call.off call.prior d.partLoan res.save res.mapped endState.gp endState.tp
    d.assets.count d.assets.output
  have valid := h.published run ok post
  have receipt := post.receipt h valid res.original res.val d.assets.room res.first d.span d.prior
  obtain ⟨j,final,jump,steps,done⟩ := endState.done_native
    (emitTick (tick + budget l (Change.next x req.writes)) + events.length) post.back receipt.exit d.exit
  exact ⟨final,_,_,⟨⟨receipt,done⟩,ok,k,path,pub,out,j,emitted,rfl,jump,steps,rfl⟩,
    post.kept.restrict (fun _ hit => hit.2)⟩

theorem Issued.pair_at {base target : Address} {other : Vector UInt8 32}
    {pub : Publication b base actual m} {pub' : Publication b target actual n}
    (one : Issued b base actual s m x req sk key buffer used pub)
    (two : Issued b target actual t n x req other alt buffer used pub')
    (same : base = target) (eq : SameCall s t) (release : Release x req sk other) :
    ∃ u v events, pub.Done u events ∧ pub'.Done v events := by
  subst target
  obtain ⟨u,v,events,_,left,right,_⟩ := one.pair two eq release
  exact ⟨u,v,events,left,right⟩

end Discv5.RecordChange.RISCV64
