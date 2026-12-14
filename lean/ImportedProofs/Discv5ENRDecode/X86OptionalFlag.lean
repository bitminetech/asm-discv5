import ImportedProofs.Discv5ENRDecode.X86IdentityBranch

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

def markOptional (t : Cpu) (mask : Val) := setFlag t .r12 120 mask 6
def flagWrite (s : Cpu) (m : Mem) (mask : Val) :=
  outputWrite s m 120 (outputRead s m 120 ||| mask)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

variable {n j : Nat} {m m' : Mem}

theorem ChangesOnly.optional (c : ChangesOnly m m' (outputBase s + BitVec.ofNat 64 j) n)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (fit : j + n ≤ 128) (outside : 80 ≤ j) :
    FieldFrame s off wire m m' := by
  obtain ⟨frame, data⟩ := c.output h o (by omega)
  exact ⟨frame, data, c.same_word (by omega) (by decide : 72 + 8 ≤ 3208) (by omega)⟩

theorem ScanState.optional (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire) (mask : Val) :
    Run a t [⟨.bin .or .q (.mem (baseAddress .r12 120)) (.imm mask), 6⟩] (markOptional t mask) ∧
    ScanState s (markOptional t mask) a off wire rows ∧
    FieldFrame s off wire t.mem (markOptional t mask).mem ∧
    (markOptional t mask).mem = flagWrite s t.mem mask := by
  have out : t.regs.get .r12 = outputBase s := r.regs.output
  have run := run_flag a t .r12 120 mask 6 r.regs.live (by rw [out]; exact o.read 120 8 (by decide))
    (by rw [out]; exact o.write 120 8 (by decide))
  have mem : (markOptional t mask).mem = flagWrite s t.mem mask := by
    simp only [markOptional, setFlag, out]; rfl
  have frame : FieldFrame s off wire t.mem (markOptional t mask).mem := by
    rw [mem]
    have change : ChangesOnly t.mem (flagWrite s t.mem mask) (outputBase s + BitVec.ofNat 64 120) 8 :=
      changes_word t.mem (outputBase s + BitVec.ofNat 64 120) (outputRead s t.mem 120 ||| mask)
    exact change.optional h o (by decide) (by decide)
  exact ⟨run, frame.scan (u := markOptional t mask) r ⟨r.regs.live, r.regs.forward, r.regs.stack,
    r.regs.input, r.regs.scratch, r.regs.output⟩ rfl rfl, frame, mem⟩

def loadDword (t : Cpu) (dst src : GPR) (n : Nat) : Cpu :=
  {t with
    regs := t.regs.set dst (Value.writeView .d (t.regs.get dst) (t.mem.readSize .d (t.regs.get src)))
    rip := t.rip + BitVec.ofNat 64 n}

theorem run_load_dword (a : Authority) (t : Cpu) (dst src : GPR) (n : Nat) (live : t.ms = none)
    (read : DataPermitted a ⟨false, t.regs.get src, 4⟩) :
    Run a t [⟨.mov .d (.reg dst) (.mem {base := some src}), n⟩] (loadDword t dst src n) := by
  refine ⟨⟨⟨[⟨false, t.regs.get src, 4⟩], ?_, by simpa using read⟩, trivial⟩, ?_, live⟩
  · change some [(⟨false, ({base := some src} : Ea).addr t (t.rip + BitVec.ofNat 64 n), 4⟩ :
      Crypto.ARM64.Imported.DataAccess)] = _
    simp [Ea.addr, Ea.offset]
  · simp only [execute, List.foldl_cons, List.foldl_nil]
    rw [step_mov_reg_mem _ _ _ live rfl]
    simp [loadDword, Ea.addr, Ea.offset]

end Discv5.ENRDecode.X86_64
