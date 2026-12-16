import ImportedProofs.Discv5PacketEncode.X86_64HeaderAccess

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

variable {j next : HeaderPoint} {xs ys : List UInt8}

/-- Compose the actual child traces and caller paths. Both the entry
    operands and the host grants must survive each intervening block. -/
theorem header_run (copy : Equal Copy.X86_64.requirements)
    (store : Equal StoreBE.X86_64.requirements)
    (w : Workspace l f i text) (ok : prepare i = .ok a)
    (record : i.flag = 2 → l.recordUsed i)
    (rel : Relocations base p calls)
    (arch : f.isa = .x86_64) (canon : ∀ k, canonical (sitePC base k) = true)
    (host : HeaderHost base p g l f text s)
    (pc : Cursor base calls 41 s)
    (regs : BodyRegisters s l i) (stack : s.regs.rsp = f.workingSP)
    (lengths : Lengths s i a)
    (args : Arguments (byteView s.mem) l i) :
    ∃ events t,
      HeaderRun (HeaderBlock base p calls g l f i a text) (headerOrder i.flag) s events t ∧
      events.length = (headerOrder i.flag).length ∧
      (Cursor base calls 94 t) ∧
      BodyRegisters t l i ∧ t.regs.rsp = f.workingSP ∧
      Lengths t i a ∧
      Ambient s t ∧ BodyFrame l f text (byteView s.mem) (byteView t.mem) ∧
      HeaderHost base p g l f text t ∧
      ClearPrefix (byteView t.mem) l i (i.iv.toList ++ headerBytes i a) := by
  let holds := fun point bytes u =>
    HeaderAt base calls l f i a point bytes u ∧ HeaderHost base p g l f text u
  have init : holds .iv [] s :=
    ⟨⟨pc,regs,stack,lengths,trivial,.start args⟩,host⟩
  have advance : ∀ {fromPoint xs toPoint ys u},
      HeaderStep l i a fromPoint xs toPoint ys → holds fromPoint xs u →
      ∃ event v, HeaderBlock base p calls g l f i a text fromPoint u event v ∧ holds toPoint ys v := by
    intro fromPoint xs toPoint ys u step current
    obtain ⟨before,env⟩ := current
    obtain ⟨event,v,block,after⟩ :=
      header_next copy store w ok rel arch canon env before step
    exact ⟨event,v,block,after,env.transport block.ambient block.frame⟩
  obtain ⟨events,t,run,finish,available⟩ := run_header ok record holds advance init
  have platform : Ambient s t :=
    run.preserves (R := Ambient) (Ambient.refl)
      Ambient.trans (fun h => h.ambient)
  have frame : BodyFrame l f text (byteView s.mem) (byteView t.mem) :=
    run.preserves (R := fun u v => BodyFrame l f text (byteView u.mem) (byteView v.mem))
      (fun _ => BodyFrame.refl w _) BodyFrame.join (fun h => h.frame)
  exact ⟨events,t,run,run.length,finish.pc,finish.regs,finish.sp,finish.lengths,
    platform,frame,available,finish.bytes⟩

end Discv5.PacketEncode.X86_64
