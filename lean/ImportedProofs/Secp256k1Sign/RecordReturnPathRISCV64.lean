import ImportedProofs.Secp256k1Sign.RecordEpilogueRISCV64
import ImportedProofs.Secp256k1Sign.RecordTailRunRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
set_option maxRecDepth 46000
set_option maxHeartbeats 4000000
attribute [local irreducible] signature wire

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RLPBytes.RISCV64 (link textRegion)

variable {s t u : CPU} {a b c d n : RegisterMachine} {layout : TranslatedMemory} {p : Placement}
    {xs : List RLPHeader.RISCV64.Access} {ys : List RLPBytes.RISCV64.Access}
    {plan env : Policy layout p} {tick now : Nat}

open Discv5.Reseed.RISCV64 (applyHistory_system applyHistory_frame)
variable {initial v : CPU} {entered start f : RegisterMachine} {events : List Copy.RISCV64.Access}

variable {signer : CPU}

variable {sk' : Vector UInt8 32}

open Discv5.Reseed.RISCV64 (NativeEffects)

structure RestoreGrant (s : CPU) : Prop where
  stack : ∀ i ∈ exitSlots, (Access.read (frameSP s + BitVec.ofNat 64 (i * 8)) .double).permitted s.mem = true
  even : s.reg 1 &&& ~~~(1#64) = s.reg 1

structure ReturnPath (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (s : CPU) (entered : RegisterMachine) (x : Input) (sk : Vector UInt8 32)
    (plan : Policy layout p) (tick : Nat) (v : CPU) (start out : RegisterMachine) : Prop where
  point : ExitPoint l (statePtr s) (workPtr s) x sk s.mem v
  saved : Saved s v
  actual : Segment layout p l plan tick v (exitBlock l) start out
  effects : NativeEffects start out
  ready : Ready layout p l s entered (exitState v) out
  abi : WrapperReturnABI s (exitState v)
  result : EndResult s.mem (exitState v).mem (statePtr s) ((exitState v).reg 10) x sk

theorem ExitPoint.return_path (h : ExitPoint l (statePtr s) (workPtr s) x sk s.mem v)
    (saved : Saved s v) (ready : Ready layout p l s entered v start)
    (os : LoopPlatform layout p l (statePtr s) (workPtr s) s entered)
    (grant : RestoreGrant s) (plan : Policy layout p) (tick : Nat) :
    ∃ out, ReturnPath layout p l s entered x sk plan tick v start out := by
  obtain ⟨out,run,eff,after,abi,result⟩ := h.scheduled ready os grant.stack grant.even saved plan tick
  exact ⟨out,h,saved,run,eff,after,abi,result⟩

theorem ReturnPath.public {s' v' entered' start' out out'}
    (a : ReturnPath layout p l s entered x sk plan tick v start out)
    (b : ReturnPath layout p l s' entered' x sk' env now v' start' out')
    (sp : s.reg 2 = s'.reg 2) :
    wrapperObservations v (exitBlock l) = wrapperObservations v' (exitBlock l) := by
  apply exit_public
  · rw [a.point.pc,b.point.pc]
  · have one := a.point.stack
    have two := b.point.stack
    rw [workPtr,frameSP,sp] at one
    rw [workPtr,frameSP] at two
    bv_omega

end Discv5.RecordBuild.RISCV64
