import ImportedProofs.Discv5ENRDecode.X86WideName

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000


variable {key value : Record}

def shiftThird (x : Val) := Value.trunc .d (Value.trunc .d x <<< 16)
def combineThird (x y : Val) := Value.trunc .d (Value.trunc .d x ||| Value.trunc .d y)

def widenThird (t : Cpu) : Cpu :=
  let v := shiftThird (t.regs.get .rcx)
  {t with
    regs := t.regs.set .rcx (Value.writeView .d (t.regs.get .rcx) v)
    flags := Flags.shiftFlags .shl .d (t.getReg .d .rcx) v 16
      (t.oracle.bits t.oracle.cursor) (t.oracle.bits (t.oracle.cursor + 1))
      (t.oracle.bits (t.oracle.cursor + 2)) t.flags
    oracle := {t.oracle with cursor := t.oracle.cursor + 3}
    rip := t.rip + 3#64}

def mergeThird (t : Cpu) : Cpu :=
  let v := combineThird (t.regs.get .rax) (t.regs.get .rcx)
  {t with
    regs := t.regs.set .rax (Value.writeView .d (t.regs.get .rax) v)
    flags := Flags.logic .d v (t.oracle.bits t.oracle.cursor) t.flags
    oracle := {t.oracle with cursor := t.oracle.cursor + 1}
    rip := t.rip + 2#64}

theorem step_third (t : Cpu) (live : t.ms = none) :
    step Special.widen.operation.instr t = widenThird t := by
  change step ⟨.shift .shl .d (.reg .rcx) (.imm8 16), 3⟩ t = _
  rw [step_shift_reg_nonzero _ _ _ _ live (by decide)]
  rfl

theorem run_merge_third (a : Authority) (t : Cpu) (live : t.ms = none) :
    Run a t [⟨.bin .or .d (.reg .rax) (.reg .rcx), 2⟩] (mergeThird t) := by
  refine ⟨⟨⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [step_or_reg_reg _ _ _ live]
  rfl

def thirdWord (wire : ByteArray) (i : Nat) :=
  Value.trunc .d (combineThird (halfValue (wireHalf wire i))
    (Value.trunc .d (shiftThird (octetValue wire.data[i+2]!))))

def thirdLoad (t : Cpu) := loadOctet (firstHalf t) .rcx 2
def thirdReady (t : Cpu) := widenThird (thirdLoad t)

theorem third_data (t : Cpu) (i : Nat)
    (low : (firstHalf t).regs.get .rax = halfValue (wireHalf wire i))
    (high : (thirdLoad t).regs.get .rcx = octetValue wire.data[i+2]!) :
    (mergeThird (thirdReady t)).regs.get .rax = thirdWord wire i := by
  have same : (thirdReady t).regs.get .rax = halfValue (wireHalf wire i) := low
  have more : (thirdReady t).regs.get .rcx = Value.trunc .d (shiftThird (octetValue wire.data[i+2]!)) := by
    simp only [thirdReady, widenThird, Regs.get_set_same, high]; rfl
  simp only [mergeThird, Regs.get_set_same, same, more]
  rfl

end Discv5.ENRDecode.X86_64
