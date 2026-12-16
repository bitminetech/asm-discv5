import ImportedProofs.Discv5PacketEncode.RISCV64HeaderBlock
import ImportedProofs.Discv5PacketEncode.HeaderCopy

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

def HeaderMove (linked : LinkedImage) (p : Placement) (base stop : Address)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (text : Address → Prop) (j : HeaderPoint) (s : Machine) (next : HeaderPoint) (ys : List UInt8) : Prop :=
  ∃ event t, HeaderBlock linked p base stop l f i a text j s event t ∧
    HeaderAt linked p base l f i a next ys t

theorem header_field {k : Field} (edge : HeaderCopy k j next)
    (proof : Equal Copy.RISCV64.requirements)
    (region : ∀ t, Filling s t → Ready linked p t base stop)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (inject : UniqueBacking p l f text)
    (start : HeaderAt linked p base l f i a j xs s)
    (use : k.active l i) (pos : 552 + xs.length = k.outputOffset)
    (rights : CopyRights linked p base (setupField l base s k) (nativeRegion l.inputArea) (nativeRegion (k.owner l)) (fieldTransfer k)) :
    HeaderMove linked p base stop l f i a text j s next (xs ++ k.bytes i) := by
  have entry : headerSite j = fieldSite k := by cases edge <;> rfl
  have exit : headerSite next = (fieldTransfer k).resume := by cases edge <;> rfl
  have before : previous l s k := by cases edge <;> exact start.ptr
  have pc := start.pc.1
  rw [entry] at pc
  obtain ⟨path,t,tr,effect,resume,code,endPtr,stack,kept,frame,bytes⟩ :=
    clear_field k proof region pc start.regs.head start.regs.out w sizes inject
      before use edge.header pos start.bytes rights
  rw [← exit] at resume
  have ptr : headerPointer l t next := by
    unfold Field.dst at endPtr
    rw [if_neg edge.header,BitVec.add_assoc] at endPtr
    cases edge <;> exact endPtr
  exact ⟨_,t,start.advance (.copy path effect) ⟨resume,code⟩ stack kept
    ((field_entry_ambient (p := p) (linked := linked) (base := base) s k l).trans
      (copy_ambient effect)) frame ptr bytes (.field edge tr)⟩

end Discv5.PacketEncode.RISCV64
