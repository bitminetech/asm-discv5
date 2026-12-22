import ImportedProofs.Discv5OnHandshake.RISCV64RecordReturn
import ImportedProofs.Discv5OnHandshake.RISCV64Leave

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData Retained)
open PacketEncode (SameBytes)
open PacketEncode.RISCV64 (ramView)
open RequestDispatch (Chain)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)
open PacketEncode.RISCV64 (ramView)
open PacketEncode.RISCV64 (fixedRegs)
open Discv5.Bucket.RISCV64 (pushState)

variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}

variable {ops more : List (Part Access)} {port : Port} {q : Pointers}

/-- A prefix of the actual execution plan has reached this state.
    Platform grants will be needed only at reachable program points. -/
def Prefix (c : Driver p linked l code d b initial) (i : Input) (ops : List (Part Access)) (s : Machine) :=
  ∃ prior trace, (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).parts i = prior ++ ops ∧ Chain (Step c i) prior initial trace s

def Visited (c : Driver p linked l code d b initial) (i : Input) (s : Machine) :=
  ∃ ops, Prefix c i ops s

theorem Prefix.next {events} (here : Prefix c i (ops ++ more) s)
    (path : Chain (Step c i) ops s events t) : Prefix c i more t := by
  obtain ⟨before,_,eq,prior⟩ := here
  exact ⟨before ++ ops,_,by rw [List.append_assoc,eq],prior.append path⟩

theorem Prefix.advance (here : Prefix c i (ops ++ more) s)
    (block : Segment c i ops s t) : Prefix c i more t := by
  obtain ⟨_,v,path⟩ := block.1
  have eq := (block.2 _ _ path).2
  subst v
  exact here.next path

structure Progress (c : Driver p linked l code d b initial) (i : Input) (ops : List (Part Access)) (s : Machine) : Prop where
  reached : Prefix c i ops s
  saves : SameBytes (ramView p (pushState p initial (MessageDecrypt.RISCV64.handshakeAddress linked) 13)) (ramView p s) (OnMessagePacket.saves l)
  fixed : fixedRegs s = fixedRegs initial

theorem Progress.visit (x : Progress c i ops s) : Visited c i s := ⟨_,x.reached⟩

theorem Progress.advance (x : Progress c i (ops ++ more) s) (block : Segment c i ops s t)
    (saved : SameBytes (ramView p s) (ramView p t) (OnMessagePacket.saves l))
    (fixed : fixedRegs t = fixedRegs s) : Progress c i more t :=
  ⟨x.reached.advance block,x.saves.trans saved,fixed.trans x.fixed⟩

theorem kept_fixed (keep : Kept s t) : fixedRegs t = fixedRegs s :=
  Prod.ext (keep.registers .x3 rfl) (keep.registers .x4 rfl)

theorem Progress.localStep {ys} (x : Progress c i (.native ys :: more) s)
    (path : BodyReplay (MessageDecrypt.RISCV64.handshakeAddress linked) (link initial) s ys t)
    (memory : t.mem = s.mem) (kept : Kept s t) :
    Progress c i more t ∧ (ramView p t) = (ramView p s) := by
  have same : (ramView p t) = (ramView p s) := by
    simp only [ramView,view,memory]
  exact ⟨⟨Prefix.advance (ops := [.native ys]) x.reached (native_segment path (.same memory kept)),
    same.symm ▸ x.saves,(kept_fixed kept).trans x.fixed⟩,same⟩

structure Awaiting (c : Driver p linked l code d b initial) (i : Input)
    (ops : List (Part Access)) (q : Pointers) (port : Port) (s : Machine) : Prop where
  progress : Progress c i (.native ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).call port) :: ops) s
  pc : s.regs.get? .PC = some (sitePC (MessageDecrypt.RISCV64.handshakeAddress linked) (entrySite port))
  sp : s.regs.get? .x2 = some (resumeSP l)
  args : Before q s port

structure Platform (c : Driver p linked l code d b initial) (i : Input) : Prop where
  origin : stackPointer initial = l.sp
  entry : SaveEntry p initial (MessageDecrypt.RISCV64.handshakeAddress linked)
  work : initial.regs.get? .x10 = some l.scratch.base
  unique : ∀ q, Retained l q → ∀ b, l.stack.Contains b ∨ l.stateArea.Contains b →
    p.physical q = p.physical b → q = b
  distinct : DistinctSlots p initial
  region : ∀ s, Visited c i s → ∀ t, Kept s t → t.mem = s.mem →
    Ready p t (MessageDecrypt.RISCV64.handshakeAddress linked) (link initial)
  target : ∀ port, Sail.BitVec.access (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild port)) 0 = 0#1
  exit : ∀ s, Visited c i s → s.regs.get? .PC = some ((MessageDecrypt.RISCV64.handshakeAddress linked) + 384#64) →
    ExitHost p initial s (MessageDecrypt.RISCV64.handshakeAddress linked)

theorem Awaiting.invoke (x : Awaiting c i ops q port s)
    (v : l.Valid d) (arch : l.isa = .riscv64) (host : Platform c i) :
    ∃ t, Segment c i [.native ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).call port)] s t ∧
      Progress c i ops t ∧ AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q port t ∧ Intact l (ramView p s) (ramView p t) := by
  obtain ⟨path,start,data,save,kept,mem⟩ :=
    call_handshake v arch (host.region _ x.progress.visit) x.pc x.sp x.args (host.target _)
  have seg := native_segment (c := c) (i := i) path (.same mem kept)
  exact ⟨_,seg,Progress.advance x.progress seg save (kept_fixed kept),start,data⟩

end Discv5.OnHandshake.RISCV64
