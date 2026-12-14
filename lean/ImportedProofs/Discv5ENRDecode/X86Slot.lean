import ImportedProofs.Discv5ENRDecode.X86IPv4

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

def slotStore (t : Cpu) (j : Nat) (src : GPR) := storeWord t .r12 (BitVec.ofNat 64 j) src 5

theorem ScanState.slot (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (j : Nat) (src : GPR) (lo : 80 ≤ j) (hi : j + 8 ≤ 120) :
    Run a t [⟨.mov .q (.mem (baseAddress .r12 (BitVec.ofNat 64 j))) (.reg src), 5⟩] (slotStore t j src) ∧
    ScanState s (slotStore t j src) a off wire rows ∧ FieldFrame s off wire t.mem (slotStore t j src).mem ∧
    (slotStore t j src).mem = outputWrite s t.mem j (t.regs.get src) := by
  have out : t.regs.get .r12 = outputBase s := r.regs.output
  have run := run_store a t .r12 (BitVec.ofNat 64 j) src 5 r.regs.live (by
    rw [out]; exact o.write j 8 (by omega))
  have mem : (slotStore t j src).mem = outputWrite s t.mem j (t.regs.get src) := by
    simp only [slotStore, storeWord, out]; rfl
  have c : ChangesOnly t.mem (slotStore t j src).mem (outputBase s + BitVec.ofNat 64 j) 8 := by
    rw [mem]; exact changes_word t.mem (outputBase s + BitVec.ofNat 64 j) (t.regs.get src)
  have f := c.optional h o (by omega) lo
  exact ⟨run, f.scan (u := slotStore t j src) r ⟨r.regs.live, r.regs.forward, r.regs.stack,
    r.regs.input, r.regs.scratch, r.regs.output⟩ rfl rfl, f, mem⟩

def ipLane (t : Cpu) (i j n : Nat) :=
  slotStore (loadWord t .rcx .r8 (BitVec.ofNat 64 i) n) j .rcx

theorem ScanState.lane (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (i j n : Nat) (lo : 80 ≤ j) (hi : j + 8 ≤ 120)
    (ptr : t.regs.get .r8 = keyAddress s off value)
    (fit : value.offset + i + 8 ≤ wire.size) :
    Run a t [⟨.mov .q (.reg .rcx) (.mem (baseAddress .r8 (BitVec.ofNat 64 i))), n⟩,
      ⟨.mov .q (.mem (baseAddress .r12 (BitVec.ofNat 64 j))) (.reg .rcx), 5⟩] (ipLane t i j n) ∧
    ScanState s (ipLane t i j n) a off wire rows ∧ FieldFrame s off wire t.mem (ipLane t i j n).mem ∧
    (ipLane t i j n).mem = outputWrite s t.mem j
      (t.mem.readSize .q (keyAddress s off value + BitVec.ofNat 64 i)) := by
  have first := run_load a t .rcx .r8 (BitVec.ofNat 64 i) n r.regs.live (by
    rw [ptr, keyAddress, BitVec.add_assoc, ← BitVec.ofNat_add]; exact r.bytes.grant _ _ fit)
  have ready : ScanState s (loadWord t .rcx .r8 (BitVec.ofNat 64 i) n) a off wire rows :=
    ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩
  obtain ⟨run, state, frame, mem⟩ := ready.slot h o j .rcx lo hi
  refine ⟨first.append run, state, frame, mem.trans ?_⟩
  change outputWrite s t.mem j ((loadWord t .rcx .r8 (BitVec.ofNat 64 i) n).regs.get .rcx) = _
  simp only [loadWord, Regs.get_set_same, ptr]

end Discv5.ENRDecode.X86_64
