import ImportedProofs.Secp256k1Sign.RecordChangeTransactRISCV64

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

variable {snapshot : List Copy.RISCV64.Access} {tick : Nat} {ep : Bool}
    {caller call : RegisterMachine} {event : EntrySet.Entry}

structure EntryAssets (r : Runtime layout p.ordinary) (b : Bucket.RISCV64.Placement)
    (m : RegisterMachine) (x : Input) (event : EntrySet.Entry) (sk : Vector UInt8 32)
    (live keep : Address → Prop) : Prop where
  loan : EntryLoan layout b p r.initial m x event sk live
  reserve : ∀ t k, AfterSave r.initial t x (Request.entry event) sk →
    Running r k (toEntry r.initial.pc t) →
    EntryBoundary r b k ∧ ∀ q, live q ∨ keep q → ¬EntrySet.RISCV64.OwnsWrite b k (b.physical q)

theorem Ticket.entry_steps
    (d : Ticket l r b m x (Request.entry event) sk key live keep buffer actual capacity used)
    (a : EntryAssets r b m x event sk live keep)
    (entry : Entered r m) (save : Saved p r.initial m n snapshot) :
    let t := projection layout n (saveCall r.initial)
    Running r n t ∧
      ∃ k, SetterSteps r (editTick snapshot) n t .entry .entry k ∧
        Running r k (toEntry r.initial.pc t) ∧
        EntryTransit layout b r.initial t n k live ∧
        Recovery.EntryFallback layout b p r.initial m k x event sk live keep := by
  obtain ⟨cpu,start⟩ := d.reopen entry save
  have access := d.access
  obtain ⟨k,steps,run,transit⟩ := cpu.entry_native (editTick snapshot) start
    access d.provision.assets.physical d.provision.assets.seen
    (fun k atCall => (a.reserve _ k start atCall).1)
  exact ⟨cpu,k,steps,run,transit,a.loan,d.provision.fallback,(a.reserve _ k start run).2⟩

theorem Ticket.entry_pair {r' : Runtime layout p.ordinary} {m' : RegisterMachine} {other : Vector UInt8 32}
    (d : Ticket l r b m x (Request.entry event) sk key live keep buffer actual capacity used)
    (d' : Ticket l r' b m' x (Request.entry event) other alt more also buffer actual capacity used)
    (eq : SameCall r.initial r'.initial) (release : Release x (Request.entry event) sk other)
    (enter : Entered r m) (enter' : Entered r' m')
    (a : EntryAssets r b m x event sk live keep) (a' : EntryAssets r' b m' x event other more also) :
    ∃ f g u u' states states' calls,
      Transaction d f u states calls ∧ Transaction d' g u' states' calls := by
  obtain ⟨n,n',snap,save,save'⟩ := eq.save d.op d'.op
  obtain ⟨first,k,steps,run,ahead,loan⟩ := d.entry_steps a enter save
  obtain ⟨second,k',steps',run',ahead',loan'⟩ := d'.entry_steps a' enter' save'
  obtain ⟨out,out',rc,tr,h,h',bound⟩ := entry_rounds eq a.loan a'.loan save save' ahead ahead'
  have cpu := (h.resumed run loan d.provision.sameRAM d.provision.assets.held
    (fun q x => (d.provision.code q x).1)).1
  have cpu' := (h'.resumed run' loan' d'.provision.sameRAM d'.provision.assets.held
    (fun q x => (d'.provision.code q x).1)).1
  let t := projection layout n (saveCall r.initial)
  let z := projection layout n' (saveCall r'.initial)
  let v := projection layout out (toEntry r.initial.pc t)
  let w := projection layout out' (toEntry r'.initial.pc z)
  have left : PrefixRun d n out t v snap (.inl tr) :=
    ⟨enter,save,rfl,first,.entry steps run h bound rfl,cpu⟩
  have right : PrefixRun d' n' out' z w snap (.inl tr) :=
    ⟨enter',save',rfl,second,.entry steps' run' h' bound rfl,cpu'⟩
  have back := (h.returned run.mapped cpu.mapped).1
  have back' := (h'.returned run'.mapped cpu'.mapped).1
  let clock := editedTick snap (.inl tr)
  cases bad : full x (Request.entry event).writes with
  | false =>
    have ready := loan.prepare_call save ahead h cpu.mapped d.provision.assets.held d.provision.off bad
    have ready' := loan'.prepare_call save' ahead' h' cpu'.mapped d'.provision.assets.held d'.provision.off bad
    obtain ⟨f,g,u,u',states,states',traces,tail,res,res'⟩ :=
      d.signed_pair (tick := clock) d' eq release save save' first second ready ready' cpu cpu' back back'
        (setter_eager layout r.initial n out .entry entryArgs)
        (setter_eager layout r'.initial n' out' .entry entryArgs)
    exact ⟨f,g,u,u',states,states',_,left.signed res,right.signed res'⟩
  | true =>
    obtain ⟨call,path,start,next⟩ := d.early_steps cpu clock back (h.launch a.loan run.mapped cpu.mapped) bad
    obtain ⟨call',path',start',next'⟩ := d'.early_steps cpu' clock back'
      (h'.launch a'.loan run'.mapped cpu'.mapped) bad
    obtain ⟨fail,grant⟩ := loan.establish save ahead h next bad
    obtain ⟨fail',grant'⟩ := loan'.establish save' ahead' h' next' bad
    obtain ⟨y,y',events,one,two,_⟩ := Recovery.failed_pair used eq fail fail' grant grant'
      h.decision.ordered d.val d'.val
    have endState := d.provision.restore_native start fail grant one
    have otherEnd := d'.provision.restore_native start' fail' grant' two
    obtain ⟨post,valid⟩ := loan.returned d.provision.fullLoan d.provision.sub save ahead h next bad one
      endState.mapped endState.gp endState.tp used d.val
    obtain ⟨post',valid'⟩ := loan'.returned d'.provision.fullLoan d'.provision.sub save' ahead' h' next' bad two
      otherEnd.mapped otherEnd.gp otherEnd.tp used d'.val
    obtain ⟨f,u,states,res⟩ := d.early save first path bad grant one endState post valid
    obtain ⟨g,u',states',res'⟩ := d'.early save' second path' bad grant' two otherEnd post' valid'
    exact ⟨f,g,u,u',states,states',_,left.short res,right.short res'⟩

end Discv5.RecordChange.RISCV64
