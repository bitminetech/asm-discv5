import ImportedProofs.Discv5ENRDecode.X86NameMatch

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

def loadOctet (t : Cpu) (dst : GPR) (j : Nat) :=
  {t with
    regs := t.regs.set dst (Value.writeView .d (t.regs.get dst)
      (Value.zext .b (t.mem.readSize .b (t.regs.get .rsi + BitVec.ofNat 64 j))))
    rip := t.rip + 4#64}

theorem run_octet (a : Authority) (t : Cpu) (dst : GPR) (j : Nat) (live : t.ms = none)
    (read : DataPermitted a ⟨false, t.regs.get .rsi + BitVec.ofNat 64 j, 1⟩) :
    Run a t [⟨.movx .zero .d .b dst (.mem (baseAddress .rsi (BitVec.ofNat 64 j))), 4⟩]
      (loadOctet t dst j) := by
  refine ⟨⟨⟨[⟨false, t.regs.get .rsi + BitVec.ofNat 64 j, 1⟩], ?_, by simpa using read⟩, trivial⟩, ?_, live⟩
  · change some [(⟨false, (baseAddress .rsi (BitVec.ofNat 64 j)).addr t (t.rip + 4#64), 1⟩ :
      Crypto.ARM64.Imported.DataAccess)] = _
    rw [address_at]
  · simp only [execute, List.foldl_cons, List.foldl_nil]
    rw [step_movx_memsrc _ _ _ _ _ live rfl]
    simp [loadOctet, Cpu.readMem, address_at]

theorem ScanState.octet (r : ScanState s t a off wire rows)
    (dst : GPR) (j : Nat) (ptr : t.regs.get .rsi = keyAddress s off key)
    (fit : key.offset + j < wire.size) :
    Run a t [⟨.movx .zero .d .b dst (.mem (baseAddress .rsi (BitVec.ofNat 64 j))), 4⟩]
      (loadOctet t dst j) ∧
    (loadOctet t dst j).regs.get dst = octetValue wire.data[key.offset+j]! := by
  refine ⟨run_octet a t dst j r.regs.live ?_, ?_⟩
  · rw [ptr, keyAddress, BitVec.add_assoc, ← BitVec.ofNat_add]; exact r.bytes.read _ fit
  · simp only [loadOctet, Regs.get_set_same, ptr, keyAddress, BitVec.add_assoc, ← BitVec.ofNat_add,
      Mem.readSize, show Size.b.bytes = 1 from rfl, Mem.readN, r.bytes.bytes _ fit,
      getElem!_pos wire.data (key.offset+j) (show key.offset+j < wire.data.size from fit)]
    simp
    rfl

end Discv5.ENRDecode.X86_64
