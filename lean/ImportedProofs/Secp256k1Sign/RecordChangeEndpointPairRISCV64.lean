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

structure EndpointAssets (r : Runtime layout p.ordinary) (b : Bucket.RISCV64.Placement)
    (m : RegisterMachine) (x : Input) (req : Request) (sk : Vector UInt8 32)
    (live keep : Address → Prop) : Prop where
  loan : EndpointLoan layout b p r.initial m x req sk live
  reserve : ∀ t k, AfterSave r.initial t x req sk →
    Running r k (toEndpoint r.initial.pc t) →
    EndpointBoundary r b k ∧ ∀ q, live q ∨ keep q → ¬SetEndpoint.RISCV64.OwnsPhysical b k (b.physical q)

theorem Ticket.endpoint_steps
    (d : Ticket l r b m x req sk key live keep buffer actual capacity used)
    (a : EndpointAssets r b m x req sk live keep)
    (entry : Entered r m) (save : Saved p r.initial m n snapshot) :
    let t := projection layout n (saveCall r.initial)
    Running r n t ∧
      ∃ k, SetterSteps r (editTick snapshot) n t .endpoint .endpoint k ∧
        Running r k (toEndpoint r.initial.pc t) ∧
        EndpointTransit layout b r.initial t n k live ∧
        Recovery.EndpointFallback layout b p r.initial m k x req sk live keep := by
  obtain ⟨cpu,start⟩ := d.reopen entry save
  have access := d.access
  rw [a.loan.endpoint] at access
  obtain ⟨k,steps,run,transit⟩ := cpu.endpoint_native (editTick snapshot) start
    a.loan.endpoint access d.provision.assets.physical d.provision.assets.seen
    (fun k atCall => (a.reserve _ k start atCall).1)
  exact ⟨cpu,k,steps,run,transit,a.loan,d.provision.fallback,(a.reserve _ k start run).2⟩

theorem Ticket.endpoint_pair {r' : Runtime layout p.ordinary} {m' : RegisterMachine} {other : Vector UInt8 32}
    (d : Ticket l r b m x req sk key live keep buffer actual capacity used)
    (d' : Ticket l r' b m' x req other alt more also buffer actual capacity used)
    (eq : SameCall r.initial r'.initial) (release : Release x req sk other)
    (enter : Entered r m) (enter' : Entered r' m')
    (a : EndpointAssets r b m x req sk live keep) (a' : EndpointAssets r' b m' x req other more also) :
    ∃ f g u u' states states' calls,
      Transaction d f u states calls ∧ Transaction d' g u' states' calls := by
  obtain ⟨n,n',snap,save,save'⟩ := eq.save d.op d'.op
  obtain ⟨first,k,steps,run,ahead,loan⟩ := d.endpoint_steps a enter save
  obtain ⟨second,k',steps',run',ahead',loan'⟩ := d'.endpoint_steps a' enter' save'
  obtain ⟨out,out',rc,tr,h,h',bound⟩ := endpoint_rounds eq a.loan a'.loan save save' ahead ahead'
  have cpu := (h.resumed run loan d.provision.sameRAM d.provision.assets.held
    (fun q x => (d.provision.code q x).1)).1
  have cpu' := (h'.resumed run' loan' d'.provision.sameRAM d'.provision.assets.held
    (fun q x => (d'.provision.code q x).1)).1
  let t := projection layout n (saveCall r.initial)
  let z := projection layout n' (saveCall r'.initial)
  let v := projection layout out (toEndpoint r.initial.pc t)
  let w := projection layout out' (toEndpoint r'.initial.pc z)
  have left : PrefixRun d n out t v snap (.inr tr) :=
    ⟨enter,save,rfl,first,.endpoint a.loan.endpoint steps run h bound rfl,cpu⟩
  have right : PrefixRun d' n' out' z w snap (.inr tr) :=
    ⟨enter',save',rfl,second,.endpoint a'.loan.endpoint steps' run' h' bound rfl,cpu'⟩
  have back := (h.returned a.loan.endpoint run.mapped cpu.mapped).1
  have back' := (h'.returned a'.loan.endpoint run'.mapped cpu'.mapped).1
  let clock := editedTick snap (.inr tr)
  cases bad : full x req.writes with
  | false =>
    have ready := loan.prepare_call save ahead h cpu.mapped d.provision.assets.held d.provision.off bad
    have ready' := loan'.prepare_call save' ahead' h' cpu'.mapped d'.provision.assets.held d'.provision.off bad
    rw [← a.loan.endpoint] at back back'
    obtain ⟨f,g,u,u',states,states',traces,tail,res,res'⟩ :=
      d.signed_pair (tick := clock) d' eq release save save' first second ready ready' cpu cpu' back back'
        (setter_eager layout r.initial n out .endpoint endpointArgs)
        (setter_eager layout r'.initial n' out' .endpoint endpointArgs)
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
    rw [← a.loan.endpoint] at path path' grant grant' one two endState otherEnd post post' valid valid'
    obtain ⟨f,u,states,res⟩ := d.early save first path bad grant one endState post valid
    obtain ⟨g,u',states',res'⟩ := d'.early save' second path' bad grant' two otherEnd post' valid'
    exact ⟨f,g,u,u',states,states',_,left.short res,right.short res'⟩

end Discv5.RecordChange.RISCV64
