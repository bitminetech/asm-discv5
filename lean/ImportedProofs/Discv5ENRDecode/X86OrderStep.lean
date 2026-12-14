import ImportedProofs.Discv5ENRDecode.X86OrderByte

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

def comparedKeys (t : Cpu) : Cpu :=
  let prev := (readKey t .rdi).zeroExtend 64
  let next := (readKey t .rsi).zeroExtend 64
  {t with regs := (t.regs.set .rax prev).set .r9 next
          flags := Flags.sub .d prev next t.flags
          rip := t.rip + 12#64}

def branchKeys (t : Cpu) := jumped (comparedKeys t) .b 11 2

def advanceKey (t : Cpu) : Cpu :=
  {t with regs := t.regs.set .rcx (t.regs.get .rcx + 1)
          flags := Flags.inc .q (t.regs.get .rcx) t.flags
          rip := t.rip + 5#64 + (-49#64)}

set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

theorem run_comparedKeys (a : Authority) (t : Cpu) (live : t.ms = none)
    (prev : DataPermitted a ⟨false, t.regs.get .rdi + t.regs.get .rcx, 1⟩)
    (next : DataPermitted a ⟨false, t.regs.get .rsi + t.regs.get .rcx, 1⟩)
    (target : canonical (t.rip + 25#64) = true) :
    Run a t Block.at377.ops (branchKeys t) := by
  have first := run_key_octet a t .rax .rdi 4 live prev
  have second := run_key_octet a _ .r9 .rsi 5 first.live next
  let v := keyOctet (keyOctet t .rax .rdi 4) .r9 .rsi 5
  have cmp : Run a v [⟨.bin .cmp .d (.reg .rax) (.reg .r9), 3⟩] (comparedKeys t) := by
    refine ⟨⟨⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
    simp only [execute, List.foldl_cons, List.foldl_nil]
    rw [step_cmp_reg_reg _ _ _ second.live]
    simp (config := {decide := true}) only [Cpu.getReg, keyOctet, Regs.get_set_ne,
      Regs.get_set_same, byte_trunc, comparedKeys, BitVec.add_assoc]
    rfl
  have jump := run_jcc a _ .b 11 2 cmp.live (by
    simp only [comparedKeys, BitVec.add_assoc]; exact target)
  exact ((first.append second).append cmp).append jump

theorem run_advanceKey (a : Authority) (t : Cpu) (live : t.ms = none)
    (target : canonical (t.rip + 5#64 + (-49#64)) = true) :
    Run a t Block.at397.ops (advanceKey t) := by
  refine ⟨⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
  simp only [Block.ops, execute, List.foldl_cons, List.foldl_nil]
  rw [step_inc_reg _ _ live, step_jmp_rel _ (by exact live) (by
    change canonical (t.rip + 3#64 + 2#64 + (-49#64)) = true
    rw [BitVec.add_assoc t.rip 3#64]; exact target)]
  simp [advanceKey, Cpu.getReg, Value.writeView_q, Flags.addResult, Value.trunc_q, BitVec.add_assoc]

end Discv5.ENRDecode.X86_64
