import ImportedProofs.Discv5PacketEncode.RISCV64HeaderAccess

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

variable {j next : HeaderPoint} {xs ys : List UInt8}

/-- Compose the actual child traces and caller paths. Both the entry
    operands and the host grants must survive each intervening block. -/
theorem header_run (copy : Equal Copy.RISCV64.requirements)
    (store : Equal StoreBE.RISCV64.requirements)
    (w : Workspace l f i text) (ok : prepare i = .ok a)
    (record : i.flag = 2 → l.recordUsed i)
    (host : HeaderMappingStable linked p base stop l f i text s)
    (pc : s.regs.get? .PC = some (sitePC linked base 48) ∧
    ImageMapped (view p s) base (image linked))
    (regs : BodyRegisters s l i a) (stack : s.regs.get? .x2 = some f.workingSP)
    (args : Arguments (ramView p s) l i) :
    ∃ events t,
      HeaderRun (HeaderBlock linked p base stop l f i a text) (headerOrder i.flag) s events t ∧
      events.length = (headerOrder i.flag).length ∧
      (t.regs.get? .PC = some (sitePC linked base 99) ∧
    ImageMapped (view p t) base (image linked)) ∧
      BodyRegisters t l i a ∧ t.regs.get? .x2 = some f.workingSP ∧
      Ambient p s t ∧ BodyFrame l f text (ramView p s) (ramView p t) ∧
      HeaderMappingStable linked p base stop l f i text t ∧
      ClearPrefix (ramView p t) l i (i.iv.toList ++ headerBytes i a) := by
  let holds := fun point bytes u =>
    HeaderAt linked p base l f i a point bytes u ∧ HeaderMappingStable linked p base stop l f i text u
  have init : holds .iv [] s :=
    ⟨⟨pc,regs,stack,trivial,.start args⟩,host⟩
  have advance : ∀ {fromPoint xs toPoint ys u},
      HeaderStep l i a fromPoint xs toPoint ys → holds fromPoint xs u →
      ∃ event v, HeaderBlock linked p base stop l f i a text fromPoint u event v ∧ holds toPoint ys v := by
    intro fromPoint xs toPoint ys u step current
    obtain ⟨before,env⟩ := current
    obtain ⟨event,v,block,after⟩ :=
      header_next copy store w ok env.current before step
    exact ⟨event,v,block,after,env.transport block.ambient block.frame⟩
  obtain ⟨events,t,run,finish,available⟩ := run_header ok record holds advance init
  have platform : Ambient p s t :=
    run.preserves (R := Ambient p) (Ambient.refl p)
      Ambient.trans (fun h => h.ambient)
  have frame : BodyFrame l f text (ramView p s) (ramView p t) :=
    run.preserves (R := fun u v => BodyFrame l f text (ramView p u) (ramView p v))
      (fun _ => BodyFrame.refl w _) BodyFrame.join (fun h => h.frame)
  exact ⟨events,t,run,run.length,finish.pc,finish.regs,finish.sp,
    platform,frame,available,finish.bytes⟩

end Discv5.PacketEncode.RISCV64
