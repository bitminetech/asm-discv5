import ImportedProofs.Secp256k1Sign.RecordChangeSettlePairRISCV64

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

structure Ticket (l : LinkLayout) (r : Runtime layout p.ordinary) (b : Bucket.RISCV64.Placement)
    (m : RegisterMachine) (x : Input) (req : Request) (sk : Vector UInt8 32) (key : Fn)
    (live keep : Address → Prop) (buffer : Address) (actual capacity used : Nat) where
  provision : Provision r b m live keep buffer actual capacity used
  op : Opening layout b p r.initial m x req sk live
  val : key.val = ofBytesBE sk.toList
  access : EventAccess r req.endpoint
  scope : BorrowScope
  build : BuildAssets l layout p r.entered (Change.next x req.writes) r.initial live keep scope
  protect : ∀ u, BuildSite r.initial u live →
    ∀ q, r.reads q → scope.protected q ∧ ¬footprint (statePtr u) (workPtr u) q
  environment : ∀ a : NestedBuild l layout p (Change.next x req.writes), a.scope = scope → a.Environment
  peers : ∀ a sc, (environment a sc).peers = r.schedule

variable {snapshot : List Copy.RISCV64.Access}

theorem Ticket.reopen
    (d : Ticket l r b m x req sk key live keep buffer actual capacity used)
    (entry : Entered r m) (save : Saved p r.initial m n snapshot) :
    let t := projection layout n (saveCall r.initial)
    Running r n t ∧ AfterSave r.initial t x req sk := by
  have cpu := entry.resume d.op.save save rfl (by
    intro q hq
    rw [← d.op.save.physical]
    exact d.op.apart q (d.provision.code q hq).1)
  exact ⟨cpu,(d.op.start save cpu.mapped).1⟩

def Ticket.resources (d : Ticket l r b m x req sk key live keep buffer actual capacity used)
    (save : Saved p r.initial m n snapshot) (cpu : Running r n t)
    (secret : a.key = sk) :
    ReturnResources r b m n t x req a.key key live keep buffer actual capacity used snapshot :=
  ⟨d.provision,save,d.op.retains save cpu.mapped d.provision.assets.seen d.provision.off,cpu.mapped,
    by rw [secret];exact d.op.data,by rw [secret];exact d.val⟩

def SignedCompletion (d : Ticket l r b m x req sk key live keep buffer actual capacity used)
    (n start : RegisterMachine) (tick : Nat) (t w : CPU) (snapshot : List Copy.RISCV64.Access)
    (final : RegisterMachine) (v : CPU) (states : Journey CPU) (tr : List Access) (tail : TailTrace) :=
  let ta := builderTick req.endpoint tick
  NativeReceipt r x req sk key buffer capacity used final v states ∧
  (Saved p r.initial m n snapshot ∧
    Retained (fun q => d.provision.backup q ∧ d.provision.stackFrame q)
      t.mem.read8 (returnedState v).mem.read8) ∧
  ∃ (a : NestedBuild l layout p (Change.next x req.writes)) (sc : a.scope = d.scope), ∃ y last,
    a.key = sk ∧ AtBuild r.initial t w x req a live keep ∧
    SignedPrefix r start a.entered w req.endpoint tick ∧ Running r a.entered a.cpu ∧
    SignedRun r.initial w x req a capacity used (d.environment a sc) ta y last tr ∧
    Settled r b t w y last (ta + budget l (Change.next x req.writes)) x req sk key
      buffer actual capacity used final v states tail

theorem Ticket.signed_pair {other : Vector UInt8 32}
    {r' : Runtime layout p.ordinary} {m' n' k' : RegisterMachine} {tick : Nat}
    (d : Ticket l r b m x req sk key live keep buffer actual capacity used)
    (d' : Ticket l r' b m' x req other alt more also buffer actual capacity used)
    (eq : SameCall r.initial r'.initial) (release : Release x req sk other)
    (save : Saved p r.initial m n snapshot) (save' : Saved p r'.initial m' n' snapshot)
    (first : Running r n t) (second : Running r' n' z)
    (left : PreparedCall r.initial t w x req sk live keep)
    (right : PreparedCall r'.initial z v x req other more also)
    (cpu : Running r k w) (cpu' : Running r' k' v)
    (back : SetterReturn r.initial.pc req.endpoint t w) (back' : SetterReturn r'.initial.pc req.endpoint z v)
    (old : Discv5.Reseed.RISCV64.KeepsEager r.initial.mem w.mem)
    (old' : Discv5.Reseed.RISCV64.KeepsEager r'.initial.mem v.mem) :
    ∃ f g u u' states states' tr tail,
      SignedCompletion d n k tick t w snapshot f u states tr tail ∧
      SignedCompletion d' n' k' tick z v snapshot g u' states' tr tail := by
  obtain ⟨a,secret,sc,one,prefixA,call⟩ := left.invoke (tick := tick) cpu back d.provision.counter d.build old
  obtain ⟨a',secret',sc',two,prefixB,call'⟩ := right.invoke (tick := tick) cpu' back' d'.provision.counter d'.build old'
  have exposed : Release x req a.key a'.key := by rw [secret,secret'];exact release
  let ta := builderTick req.endpoint tick
  obtain ⟨_,y,y',last,last',tr,run,run'⟩ := one.pair two eq (d.environment a sc)
    (d'.environment a' sc') ta ta d.provision.assets.room exposed
  obtain ⟨f,g,u,u',states,states',tail,endA,endB⟩ :=
    one.settle_pair two run run' (d.resources save first secret) (d'.resources save' second secret')
      call call' (by rw [sc];exact d.protect _ one.site)
      (by rw [sc'];exact d'.protect _ two.site) eq exposed
  obtain ⟨endA,keptA⟩ := endA
  obtain ⟨endB,keptB⟩ := endB
  rw [secret] at endA
  rw [secret'] at endB
  exact ⟨f,g,u,u',states,states',tr,tail,
    ⟨endA.1,⟨save,keptA⟩,a,sc,y,last,secret,one,prefixA,call,run,endA⟩,
    endB.1,⟨save',keptB⟩,a',sc',y',last',secret',two,prefixB,call',run',endB⟩

end Discv5.RecordChange.RISCV64
