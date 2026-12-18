import ImportedProofs.Discv5HandleMessage.X86_64Writes

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 280000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}

open OnPong.X86_64 (CopyArgs Returned)
open PacketEncode (SameBytes)

def moveCall (base : Address) (k : Site) (s : Cpu) :=
  (s.push .q (sitePC base k)).setRip (childPC base .copy)

theorem move_args (base dst src : Address) (n : Nat) (k : Site) (s : Cpu)
    (bound : n < 2^64)
    (x : s.regs.rdi = dst)
    (y : s.regs.rsi = src)
    (z : s.regs.rdx = BitVec.ofNat 64 n) :
    CopyArgs dst src n (moveCall base k s) := by
  have eq := congrArg BitVec.toNat z
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] at eq
  exact ⟨x,y,eq⟩

theorem body_args (base : Address) (small : body.size ≤ 1279)
    (out : s.regs.r12 = (encodedArea l).base)
    (ptr : s.regs.rbx = inputStart l offset)
    (len : s.regs.rbp = BitVec.ofNat 64 (body.size+1)) :
    CopyArgs ((encodedArea l).base + 24) (inputStart l offset + 1) body.size
      (moveCall base 23 (fillState base (encodedArea l).base s)) := by
  obtain ⟨a,b,c,_⟩ := fill_args base (encodedArea l).base s
  rw [out] at a
  rw [ptr] at b
  rw [len,BitVec.ofNat_add,BitVec.add_assoc] at c
  have e := c.trans (BitVec.add_zero (BitVec.ofNat 64 body.size))
  exact move_args _ _ _ _ _ _ (by omega) a b e

theorem id_args (base off : Address) (n : Nat) (small : n ≤ 8)
    (ptr : s.regs.r15 = l.scratch.base)
    (len : s.regs.rbp = BitVec.ofNat 64 n) :
    CopyArgs (l.scratch.base+64) (l.scratch.base+9408+off) n
      (moveCall base 51 (addressState base off s)) := by
  obtain ⟨a,b,c,_⟩ := address_args base off s
  rw [ptr] at a b
  rw [len] at c
  exact move_args _ _ _ _ _ _ (by omega) a b c

theorem move_preserves {m : Arm64.Memory} (base : Address) (k : Site)
    (prior : SameBytes m (byteView s.mem) l.scratch)
    (sep : ∀ j < 8, ¬ l.scratch.Contains (s.regs.rsp-8#64+BitVec.ofNat 64 j)) :
    SameBytes m (byteView (moveCall base k s).mem) l.scratch := by
  refine prior.trans ⟨prior.valid,?_⟩
  intro z hit
  have frame := (put_word l s.mem (s.regs.rsp-8#64) (sitePC base k)).frame z hit
  have miss : ¬ Zero.ARM64.Within (s.regs.rsp-8#64) 8 z := by
    rintro ⟨j,hj,rfl⟩
    exact sep j hj hit
  exact frame miss

end Discv5.HandleMessage.X86_64
