import ImportedProofs.Discv5PacketEncode.ARM64HeaderAccess

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

variable {j next : HeaderPoint} {xs ys : List UInt8}

/-- Compose the actual child traces and caller paths. Both the entry
    operands and the host grants must survive each intervening block. -/
theorem header_run (copy : Equal Copy.ARM64.requirements)
    (store : Equal StoreBE.ARM64.requirements)
    (w : Workspace l f i text) (ok : prepare i = .ok a)
    (record : i.flag = 2 → l.recordUsed i)
    (rel : Relocations base p calls)
    (host : HeaderHost base p l f text s)
    (pc : Cursor base calls 43 s)
    (regs : BodyRegisters s l i a) (stack : s.sp = f.workingSP)
    (args : Arguments s.mem l i) :
    ∃ events t,
      HeaderRun (HeaderBlock base p calls l f i a text) (headerOrder i.flag) s events t ∧
      events.length = (headerOrder i.flag).length ∧
      (Cursor base calls 92 t) ∧
      BodyRegisters t l i a ∧ t.sp = f.workingSP ∧
      Ambient s t ∧ BodyFrame l f text s.mem t.mem ∧
      HeaderHost base p l f text t ∧
      ClearPrefix t.mem l i (i.iv.toList ++ headerBytes i a) := by
  let holds := fun point bytes u =>
    HeaderAt base calls l f i a point bytes u ∧ HeaderHost base p l f text u
  have init : holds .iv [] s :=
    ⟨⟨pc,regs,stack,trivial,.start args⟩,host⟩
  have advance : ∀ {fromPoint xs toPoint ys u},
      HeaderStep l i a fromPoint xs toPoint ys → holds fromPoint xs u →
      ∃ event v, HeaderBlock base p calls l f i a text fromPoint u event v ∧ holds toPoint ys v := by
    intro fromPoint xs toPoint ys u step current
    obtain ⟨before,env⟩ := current
    obtain ⟨event,v,block,after⟩ :=
      header_next copy store w ok rel env before step
    exact ⟨event,v,block,after,env.transport block.ambient block.frame⟩
  obtain ⟨events,t,run,finish,available⟩ := run_header ok record holds advance init
  have platform : Ambient s t :=
    run.preserves (R := Ambient) (Ambient.refl)
      Ambient.trans (fun h => h.ambient)
  have frame : BodyFrame l f text s.mem t.mem :=
    run.preserves (R := fun u v => BodyFrame l f text u.mem v.mem)
      (fun _ => BodyFrame.refl w _) BodyFrame.join (fun h => h.frame)
  exact ⟨events,t,run,run.length,finish.pc,finish.regs,finish.sp,
    platform,frame,available,finish.bytes⟩

end Discv5.PacketEncode.ARM64
