import ImportedProofs.Secp256k1Sign.RecordChangeNativeTailRISCV64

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

structure Provision (r : Runtime layout p.ordinary) (b : Bucket.RISCV64.Placement)
    (m : RegisterMachine) (live keep : Address → Prop)
    (buffer : Address) (actual capacity used : Nat) where
  initial : Admitted r
  sameRAM : b.ordinary = p.ordinary
  stackFrame : Address → Prop
  assets : OutputAssets layout b r.entered r.initial live keep stackFrame buffer actual capacity used
  counter : CounterAccess r
  exit : ExitAccess r
  backup : Address → Prop
  fullLoan : StackLoan layout p r.initial m backup
  partLoan : StackLoan layout p r.initial m stackFrame
  saved : covers backup buffer capacity
  prior : ∀ j < 24 + used, j < 16 ∨ 24 ≤ j → stackFrame (buffer + BitVec.ofNat 64 j)
  sub : ∀ q, backup q → keep q
  fallback : Recovery.Fallback layout p r.initial m live keep
  off : ∀ q, live q → Outside r.initial q
  span : covers live buffer capacity
  text : covers live r.initial.pc image.length
  code : ∀ q, (r.initial.mem.perm q).x = true → live q ∧ backup q ∧ stackFrame q
  boundary : ∀ n, SystemRegistersAgree r.entered n → RAMFrame p.ordinary r.entered n →
    LinuxBoundary p n (codeRegion (copyPC r.initial)) (dstLoan r.initial) (srcLoan r.initial)

theorem Provision.restore_native {tr}
    (d : Provision r b m live keep buffer actual capacity used)
    (cpu : Running r k (toRestore r.initial.pc w))
    (failed : Recovery.Failed r.initial w x req sk)
    (grant : Recovery.Grant layout p r.initial.pc w k)
    (done : Recovery.Restored p r.initial.pc w k out tr) :
    Running r out (projection layout out (toRestore r.initial.pc w)) := by
  have site := Recovery.ready grant
  have entry := site.entry grant
  have projectionState := copy_projection entry done.1.1 cpu.mapped
  apply cpu.resume projectionState
  intro q exec
  refine Discv5.Reseed.RISCV64.copy_preserved_cell entry done.1.1 cpu.mapped q ?_
  rintro ⟨i,hi,overlap⟩
  have length : (Copy.RISCV64.output k).size = 1544 := by
    rw [Copy.RISCV64.output,Copy.RISCV64.count,site.length]
    rfl
  have dst : Copy.RISCV64.pointer k = rootPtr r.initial + 496 := by
    rw [Copy.RISCV64.pointer,site.dst,failed.state]
    rfl
  rw [← cpu.permission] at exec
  rw [length] at hi
  rw [dst,← grant.physical] at overlap
  exact d.fullLoan.off q (d.code q exec).2.1 i hi (BitVec.eq_of_toNat_eq overlap)

theorem Provision.emit_native {base tr} {pub : Publication b base actual k}
    (d : Provision r b m live keep buffer actual capacity used)
    (cpu : Running r k w)
    (off : ∀ q, d.stackFrame q → untouched b k q)
    (done : pub.Done out tr) :
    Running r out (projection layout out w) := by
  have projected := emit_projection pub.entry done.1 cpu.mapped
  rw [d.sameRAM] at projected
  have held := publish_retains pub done (live := d.stackFrame) off
  exact cpu.frame projected d.assets.physical d.partLoan.visible (fun q hq => (d.code q hq).2.2) held

structure ReturnResources (r : Runtime layout p.ordinary) (b : Bucket.RISCV64.Placement)
    (m n : RegisterMachine) (t : CPU) (x : Input) (req : Request) (sk : Vector UInt8 32) (key : Fn)
    (live keep : Address → Prop) (buffer : Address) (actual capacity used : Nat)
    (snapshot : List Copy.RISCV64.Access) where
  provision : Provision r b m live keep buffer actual capacity used
  save : Saved p r.initial m n snapshot
  first : Retained live r.initial.mem.read8 t.mem.read8
  mapped : VirtualState layout n t
  original : StateInput r.initial.mem (rootPtr r.initial) x sk
  val : key.val = ofBytesBE sk.toList

end Discv5.RecordChange.RISCV64
