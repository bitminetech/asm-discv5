import Proofs.Discv5ShellReceiveMacOSX86Retry

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
    {m n o : Mem} {pc : Nat} {op : Service}


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
variable {api : Val} {rights : Clock.Rights} {req : ReceiveRequest} {c : ClockReply}
  {due : Nat} {old : CancelState} {r : QueueOutput} {q : Queue}

variable {origin : Nat} {reg : Registration origin due}

variable {bitmap : Val}

variable {poll : PairPollResult due origin} {socket flags : BitVec 16}


open Discv5.ShellReceive (Event)
variable {event : Event}

open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellReceive (received)
variable {g : Grants} {table : DescriptorTable}

variable {p x y : Val} {size : Nat}

variable {fd : Val} {bytes : Nat → BitVec 8}


def ContainsBytes (p x y : Val) (m : Mem) (bytes : Nat → BitVec 8) :=
  ∀ i < bitmapBytes x y, m.read (p+BitVec.ofNat 64 i) = bytes i

def markByte (p fd : Val) (m : Mem) :=
  let z := p+BitVec.ofNat 64 (fd.toNat/8)
  m.write z (m.read z ||| (1#8 <<< (fd.toNat%8)))

theorem mark_store (m : Mem) (z : Val) (i : Nat) :
    m.writeSize .b z (Value.trunc .b (m.readSize .b z ||| (1#64 <<< i))) =
      m.write z (m.read z ||| (1#8 <<< i)) := by
  change m.write z ((Value.trunc .b (m.readSize .b z ||| (1#64 <<< i))).setWidth 8) = _
  apply congrArg (m.write z)
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have mask : ∀ k : Fin 8, (255#64).getLsbD k.val = true := by decide +kernel
  have one : (1#64).getLsbD (j-i) = (1#8).getLsbD (j-i) := by
    have all : ∀ k : Fin 8, (1#64).getLsbD k.val = (1#8).getLsbD k.val := by decide +kernel
    exact all ⟨j-i,by omega⟩
  simp only [Mem.readSize,Size.bytes,Mem.readN,Value.trunc,Size.mask,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,
    show j < 64 by omega,hj,one]
  simp [show j < 8 from hj,mask ⟨j,hj⟩]

theorem bitmap_fit (b : SetSpace s process p x y) : bitmapBytes x y ≤ 2^64 := by
  have := b.range;omega

theorem mark_effect (b : SetSpace s process p x y) (data : ContainsBytes p x y m bytes)
    (inside : fd.toNat/8 < bitmapBytes x y) :
    OnSet p x y m (markByte p fd m) ∧
      ContainsBytes p x y (markByte p fd m) (fun i => bytes i ||| descriptorMaskByte fd.toNat i) := by
  refine ⟨fun z sep => Mem.read_write_ne _ _ _ _ (sep _ inside),?_⟩
  intro i hi
  unfold markByte
  dsimp only
  by_cases same : i = fd.toNat/8
  · subst i;rw [Mem.read_write_same,data _ inside,descriptorMaskByte,if_pos rfl]
  · have apart : p+BitVec.ofNat 64 i ≠ p+BitVec.ofNat 64 (fd.toNat/8) := by
      intro eq
      rw [BitVec.add_right_inj] at eq
      have natural := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat] at natural
      have := bitmap_fit b
      omega
    rw [Mem.read_write_ne _ _ _ _ apart,data _ hi,descriptorMaskByte,if_neg same]
    exact BitVec.or_zero.symm

theorem bound_bytes (b : PairBounds x y size) :
    x.toNat/8 < bitmapBytes x y ∧ y.toNat/8 < bitmapBytes x y := by
  obtain ⟨_,_,lo,hi,_⟩ := select_bounds b.socket b.queue b.limit
  unfold bitmapBytes
  omega

theorem index_effect (h : u.regs.rax = p) (k : u.regs.rcx = fd) (bound : fd.toNat < 2^31) :
    byteAddress u = p + BitVec.ofNat 64 (fd.toNat/8) ∧ bitIndex u = fd.toNat%8 := by
  have sign : u.regs.rcx.getLsbD 31 = false := by
    rw [k,BitVec.getLsbD,Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt bound];rfl
  have addr := (descriptor_addresses u sign).1
  rw [h,k,trunc_fd bound] at addr
  refine ⟨addr,?_⟩
  change (Value.trunc .d u.regs.rcx).toNat % 8 = _
  rw [k,trunc_fd bound]

end Timer

end Discv5.ShellReceive.MacOS.X86_64
