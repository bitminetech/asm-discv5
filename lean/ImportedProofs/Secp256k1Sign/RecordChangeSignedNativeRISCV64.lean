import ImportedProofs.Secp256k1Sign.RecordChangeEagerRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeMotionRISCV64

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
    {a b : NestedBuild l layout p (Change.next x req.writes)}

open Crypto.Baseline (BorrowScope)
variable {r : Runtime layout p.ordinary} {scope : BorrowScope}

def beforeBuilder (ep : Bool) (tick : Nat) :=
  checkTick tick ep + Segment.check.code.length

def builderTick (ep : Bool) (tick : Nat) :=
  beforeBuilder ep tick + Segment.increment.code.length + Segment.build.code.length + 1

def SignedPrefix (r : Runtime layout p.ordinary) (m n : RegisterMachine) (w : CPU)
    (ep : Bool) (tick : Nat) :=
  let s := afterSetter ep w
  ∃ q z, StatusRun r tick ep m w q ∧
    r.localRun (beforeBuilder ep tick) q s .increment z ∧
    InvokeRun r (beforeBuilder ep tick + Segment.increment.code.length) z
      (Numbered s true) .build .build n

theorem PreparedCall.invoke {tick : Nat}
    (h : PreparedCall r.initial t w x req sk live keep)
    (cpu : Running r m w)
    (back : SetterReturn r.initial.pc req.endpoint t w)
    (rights : CounterAccess r)
    (assets : BuildAssets l layout p r.entered (Change.next x req.writes) r.initial live keep scope)
    (old : Discv5.Reseed.RISCV64.KeepsEager r.initial.mem w.mem) :
    ∃ a : NestedBuild l layout p (Change.next x req.writes),
      a.key = sk ∧ a.scope = scope ∧ AtBuild r.initial t w x req a live keep ∧
      SignedPrefix r m a.entered w req.endpoint tick ∧ Running r a.entered a.cpu := by
  obtain ⟨q,first,checkedState⟩ := cpu.check tick back
  have ip : (afterSetter req.endpoint w).pc = r.initial.pc + 102 := by
    rcases h.progress.2.2.2 with path | path
    · exact path.2.1
    · exact False.elim (by have := h.reach.data.room;rw [path.1] at this;contradiction)
  obtain ⟨z,second,inc,pos⟩ := checkedState.count (beforeBuilder req.endpoint tick) true ip h.reach.root rights
  obtain ⟨n,third,run⟩ := inc.build_native (beforeBuilder req.endpoint tick + Segment.increment.code.length) pos
  have atSite : Running r n (signingCall r.initial.pc (afterSetter req.endpoint w)) := run
  obtain ⟨a,secret,entered,sc,call⟩ := h.at_build assets atSite.mapped atSite.system atSite.ram atSite.permission
    (h.eager old)
  subst n
  exact ⟨a,secret,sc,call,⟨q,z,first,second,third⟩,by rw [call.cpu];exact atSite⟩

theorem AtBuild.resume_native {e : a.Environment} {tick y last tr}
    (h : AtBuild r.initial t w x req a live keep)
    (cpu : Running r a.entered a.cpu)
    (start : Admitted r) (text : covers live r.initial.pc image.length)
    (held : ∀ q, r.reads q → a.scope.protected q ∧ ¬footprint (statePtr a.cpu) (workPtr a.cpu) q)
    (run : SignedRun r.initial w x req a capacity used e tick y last tr) :
    Running r last (RecordBuild.RISCV64.exitState y) := by
  obtain ⟨_,_,path,_⟩ := run.bound
  obtain ⟨view,sys,ram,eff⟩ := run.platform
  refine ⟨(h.installed run start.text text cpu.permission).code,view,cpu.system.trans sys,
    fun q => (cpu.permission q).trans (path.ready.perms q),?_,cpu.ram.trans ram,cpu.effects.trans eff,
    path.abi.gp.trans cpu.gp,path.abi.tp.trans cpu.tp⟩
  intro q hq eager
  have same := run.frame q (held q hq).1 (held q hq).2
  have old := cpu.eager q hq eager
  simpa only [Arm64.Memory.isLazyFree,same] using old

end Discv5.RecordChange.RISCV64
