import ImportedProofs.Discv5PacketEncode.X86_64Invocations

namespace Discv5.PacketEncode.X86_64

open Crypto.HMACSHA256 (BorrowedNative)
open EthLibPacket.Networking.Discv5
open Crypto.X86_64 (byteView_read64)

set_option maxRecDepth 26000
set_option maxHeartbeats 2200000

variable {l : Layout} {i j : Input} {a b : Authdata} {base link : BitVec 64} {f : Discv5.PacketEncode.Frame}

structure MaskSite (l : Layout) (f : Discv5.PacketEncode.Frame) (link : BitVec 64)
    (s : X86.Cpu) : Prop where
  stack : s.regs.get .rsp = f.childSP
  link : s.mem.readSize .q (s.regs.get .rsp) = link
  arg0 : s.regs.get .rdi = l.dest
  arg1 : s.regs.get .rsi = l.head
  arg2 : s.regs.get .rdx = f.plain.base
  arg3 : s.regs.get .rcx = f.masked.base

section
open Crypto.AES128CTR.X86_64

theorem mask_public {u v : WrapperInvocation base}
    (left : MaskSite l f link u.cpu) (right : MaskSite l f link v.cpu)
    (one : MaskArguments u i a) (two : MaskArguments v j b)
    (sizes : Buffers l i a) (other : Buffers l j b)
    (header : (clear i a).size = (clear j b).size) :
    wrapperSpecification.samePublic u v := by
  have cap : wrapperOutputCapacity u.cpu = wrapperOutputCapacity v.cpu :=
    BitVec.eq_of_toNat_eq (one.capacity.trans two.capacity.symm)
  have count : wrapperInputCount u.cpu = wrapperInputCount v.cpu := by
    have len := sizes.clearLen
    have second := other.clearLen
    have eq : (plainHeader i a).size = (plainHeader j b).size := by omega
    have val : u.input.bytes.size = v.input.bytes.size := by rw [one.input,two.input]; exact eq
    rw [wrapperInputCount,wrapperInputCount,byteView_read64,byteView_read64]
    rw [u.inputEncoding.count,v.inputEncoding.count,val]
  have offsets : u.input.offset = v.input.offset := by rw [one.input,two.input]; rfl
  refine ⟨⟨⟨u.pc.trans v.pc.symm,?_⟩,cap,count,?_⟩,left.link.trans right.link.symm⟩
  case refine_2 =>
    rw [byteView_read64,byteView_read64,u.inputEncoding.offset,v.inputEncoding.offset,offsets]
  intro r member
  simp only [wrapperPublicRegisters,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact left.stack.trans right.stack.symm
  · exact left.arg0.trans right.arg0.symm
  · exact left.arg1.trans right.arg1.symm
  · exact left.arg2.trans right.arg2.symm
  · exact left.arg3.trans right.arg3.symm

theorem mask_timing {u v : WrapperInvocation base}
    (left : MaskSite l f link u.cpu) (right : MaskSite l f link v.cpu)
    (one : MaskArguments u i a) (two : MaskArguments v j b)
    (sizes : Buffers l i a) (other : Buffers l j b)
    (header : (clear i a).size = (clear j b).size)
    (envU : wrapperSpecification.Environment u) (envV : wrapperSpecification.Environment v)
    (profile : wrapperSpecification.Profile base) :
    ∃ outU outV events cost,
      wrapperSpecification.costed u envU profile events outU cost ∧
      wrapperSpecification.costed v envV profile events outV cost := by
  have paired : BorrowedNative.Timing wrapperSpecification := aes128_ctr.equal.instructionTiming
  exact paired u v envU envV (mask_public left right one two sizes other header) profile

end

structure SealSite (l : Layout) (f : Discv5.PacketEncode.Frame) (link : BitVec 64)
    (s : X86.Cpu) : Prop where
  stack : s.regs.get .rsp = f.childSP
  link : s.mem.readSize .q (s.regs.get .rsp) = link
  arg0 : s.regs.get .rdi = l.key
  arg1 : s.regs.get .rsi = l.head + 16#64
  arg2 : s.regs.get .rdx = l.message.base
  arg3 : s.regs.get .rcx = l.output.base
  arg4 : s.regs.get .r8 = f.ciphertext.base

section
open Crypto.AES128GCMAE.X86_64

theorem seal_public {u v : Invocation base}
    (left : SealSite l f link u.cpu) (right : SealSite l f link v.cpu)
    (one : SealArguments u l i a) (two : SealArguments v l j b)
    (body : i.message.size = j.message.size)
    (header : (clear i a).size = (clear j b).size) :
    specification.samePublic u v := by
  have capacity := BitVec.eq_of_toNat_eq (one.capacity.trans two.capacity.symm)
  have lengths : u.plaintext.bytes.size = v.plaintext.bytes.size := by
    rw [one.input,two.input]
    exact body
  have offsets : u.plaintext.offset = v.plaintext.offset := by rw [one.input,two.input]; rfl
  have associated : u.associated.bytes.size = v.associated.bytes.size := by
    rw [one.aad,two.aad]
    exact header
  have payload : u.associated.offset = v.associated.offset := by rw [one.aad,two.aad]; rfl
  refine ⟨?_,left.link.trans right.link.symm,capacity,lengths,offsets,associated,payload⟩
  intro r member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact left.arg0.trans right.arg0.symm
  · exact left.arg1.trans right.arg1.symm
  · exact left.arg2.trans right.arg2.symm
  · exact left.arg3.trans right.arg3.symm
  · exact left.arg4.trans right.arg4.symm
  · exact left.stack.trans right.stack.symm

theorem seal_timing {u v : Invocation base}
    (left : SealSite l f link u.cpu) (right : SealSite l f link v.cpu)
    (one : SealArguments u l i a) (two : SealArguments v l j b)
    (body : i.message.size = j.message.size)
    (header : (clear i a).size = (clear j b).size)
    (envU : specification.Environment u) (envV : specification.Environment v)
    (profile : specification.Profile base) :
    ∃ outU outV events cost,
      specification.costed u envU profile events outU cost ∧
      specification.costed v envV profile events outV cost := by
  have paired : BorrowedNative.Timing specification := Crypto.AES128GCMAE.X86_64.equal.instructionTiming
  exact paired u v envU envV (seal_public left right one two body header) profile

end

end Discv5.PacketEncode.X86_64
