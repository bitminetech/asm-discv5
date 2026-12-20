import ImportedProofs.Secp256k1Sign.RecordEpilogueX86_64
import ImportedProofs.Secp256k1Sign.RecordTailRunX86_64

namespace Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
set_option maxRecDepth 46000
set_option maxHeartbeats 4000000
attribute [local irreducible] signature wire

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Copy.X86_64 (Grants Observation)
variable {s t u : Cpu} {xs : List RLPHeader.X86_64.Access}
    {ys : List RLPBytes.X86_64.Access} {a : RLPHeader.X86_64.Authority}
    {b : RLPBytes.X86_64.Authority} {g : Grants}

variable {v : Cpu} {events : List Observation}

variable {initial : Cpu} {signer : Cpu}

variable {sk' : Vector UInt8 32}

open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

structure ReturnPath (s : Cpu) (x : Input) (sk : Vector UInt8 32) (v : Cpu) : Prop where
  point : ExitPoint s.rip (statePtr s) (workPtr s) x sk (byteView s.mem) v
  saved : Saved s v
  abi : Returned s v (execute leave v)
  result : EndResult (byteView s.mem) (byteView (execute leave v).mem) (statePtr s) (execute leave v).regs.rax x sk

theorem ExitPoint.return_path (h : ExitPoint s.rip (statePtr s) (workPtr s) x sk (byteView s.mem) v)
    (saved : Saved s v) (live : s.ms = none) (target : canonical (returnPC s) = true) :
    ReturnPath s x sk v := by
  obtain ⟨abi,result⟩ := h.restore live target saved
  exact ⟨h,saved,abi,result⟩

theorem ReturnPath.public {s' v' : Cpu} (a : ReturnPath s x sk v) (b : ReturnPath s' x sk' v')
    (base : s.rip = s'.rip) (sp : s.regs.rsp = s'.regs.rsp) :
    parentTrace leave v = parentTrace leave v' := by
  refine exit_public ?_ ?_ a.point.live b.point.live
  · rw [a.point.pc,b.point.pc,base]
  · change v.regs.rsp = v'.regs.rsp
    rw [a.point.stack,b.point.stack,workPtr,workPtr,sp]

end Discv5.RecordBuild.X86_64
