import ImportedProofs.Discv5ENRDecode.X86PairSetup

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

def pairOffset (n : Nat) := 136 + 24 * n
def pairPtr (s : Cpu) (n : Nat) := outputBase s + BitVec.ofNat 64 (pairOffset n)
def pairAddr : Ea := {base := some .r12, index := some .r10, disp := 136}

def pairDest (t : Cpu) :=
  {t with regs := t.regs.set .r10 (t.regs.get .r12 + t.regs.get .r10 + 136), rip := t.rip + 8#64}

def subReg (t : Cpu) (dst src : GPR) :=
  {t with
    regs := t.regs.set dst (t.regs.get dst - t.regs.get src)
    flags := Flags.sub .q (t.regs.get dst) (t.regs.get src) t.flags
    rip := t.rip + 3#64}

def putField (m : Mem) (p : Val) (disp value : Val) :=
  m.writeSize .d (p + disp) (Value.trunc .d value)

def storeField (t : Cpu) (src : GPR) (disp : Val) (n : Nat) :=
  {t with
    mem := putField t.mem (t.regs.get .r10) disp (t.regs.get src),
    rip := t.rip + BitVec.ofNat 64 n}

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

theorem run_dest (a : Authority) (t : Cpu) (live : t.ms = none) :
    Run a t [⟨.lea .q .r10 pairAddr, 8⟩] (pairDest t) := by
  refine ⟨⟨⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [step_lea _ _ _ live rfl]
  simp [pairDest, pairAddr, Scale.toVal, Ea.offset, Value.writeView_q]

theorem run_sub (a : Authority) (t : Cpu) (dst src : GPR) (live : t.ms = none) :
    Run a t [⟨.bin .sub .q (.reg dst) (.reg src), 3⟩] (subReg t dst src) := by
  refine ⟨⟨⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [step_sub_reg_reg _ _ _ live]
  simp [subReg, Cpu.getReg, Value.trunc_q, Flags.subResult, Value.writeView_q]

theorem run_store_field (a : Authority) (t : Cpu) (src : GPR) (disp : Val) (n : Nat)
    (live : t.ms = none) (write : DataPermitted a ⟨true, t.regs.get .r10 + disp, 4⟩) :
    Run a t [⟨.mov .d (.mem (baseAddress .r10 disp)) (.reg src), n⟩] (storeField t src disp n) := by
  refine ⟨⟨⟨[⟨true, t.regs.get .r10 + disp, 4⟩], ?_, by simpa using write⟩, trivial⟩, ?_, live⟩
  · change some [(⟨true, (baseAddress .r10 disp).addr t (t.rip + BitVec.ofNat 64 n), 4⟩ :
      Crypto.ARM64.Imported.DataAccess)] = _
    rw [address_at]
  · simp only [execute, List.foldl_cons, List.foldl_nil]
    rw [step_mov_mem_reg _ _ _ live rfl, address_at]
    rfl

variable {n j : Nat}

theorem OutputRights.field (o : OutputRights s a off wire) (room : n < 128)
    (dst : t.regs.get .r10 = pairPtr s n) (fit : j + 4 ≤ 24) :
    DataPermitted a ⟨true, t.regs.get .r10 + BitVec.ofNat 64 j, 4⟩ := by
  rw [dst, pairPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact o.write _ _ (by unfold pairOffset; omega)

theorem output_slot (r : ParseRegisters s t) (scale : t.regs.get .r10 = BitVec.ofNat 64 (24 * n)) :
    (pairDest t).regs.get .r10 = pairPtr s n := by
  change t.regs.get .r12 + t.regs.get .r10 + 136 = _
  rw [r.output, scale, pairPtr, outputBase, pairOffset, BitVec.ofNat_add, BitVec.add_assoc]
  rw [BitVec.add_comm (BitVec.ofNat 64 (24 * n))]
  rfl

end Discv5.ENRDecode.X86_64
