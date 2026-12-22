import ImportedProofs.Secp256k1Sign.StepRestoreARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {v : State} {status : Word}

/-- Instructions and stack permissions used by the common epilogue. -/
structure ExitAccess (s t : State) : Prop where
  aligned : t.sp &&& 15#64 = 0#64
  reads : ∀ i : Fin 12, t.mem.canRead (t.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true

structure Exited (l : LinkLayout) (base : Word) (s t v : State) (status : Word) : Prop where
  run : Run l base t (decodedEvents leaveOps t) v
  abi : RecordBuild.ARM64.Returned s v
  memory : v.mem = t.mem
  result : v.readReg64 .x0 = status

structure BeforeExit (P : Word → Prop) (l : LinkLayout) (base : Word)
    (s t : State) (status : Word) : Prop where
  pc : t.pc = base+680
  stack : t.sp = s.sp - 96
  result : t.readReg64 .x0 = status
  live : t.status = .Running
  code : (image l base).CodeLoaded t.mem
  saved : Stable P (opened s) t

theorem BeforeExit.close (h : BeforeExit P l base s t status)
    (entry : Begin l base s)
    (span : HeldStack P s) (g : ExitAccess s t) :
    Exited l base s t (restored t) status := by
  obtain ⟨abi,mem,value⟩ := restore_abi entry span h.saved h.stack h.live g.aligned g.reads
  exact ⟨(leave_fragment l h.pc).run h.code abi.live,abi,mem,value.trans h.result⟩

end Discv5.Step.ARM64
