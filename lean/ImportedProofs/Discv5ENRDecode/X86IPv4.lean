import ImportedProofs.Discv5ENRDecode.X86FieldSize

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

def ipData (t : Cpu) := storeIPv4 (loadDword t .rcx .r8 3) .rcx 80 5
def ipFinish (t : Cpu) := jumpTo (markOptional (ipData t) 1) 235 5

def ipWrite (s : Cpu) (m : Mem) (off : Nat) (value : Record) :=
  putField m (outputBase s) 80 (m.readSize .d (keyAddress s off value))

theorem ScanState.ip_data (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (args : Dispatch base s t off key value) (fit : value.offset + 4 ≤ wire.size) :
    Run a t [⟨.mov .d (.reg .rcx) (.mem {base := some .r8}), 3⟩,
      ⟨.mov .d (.mem (baseAddress .r12 80)) (.reg .rcx), 5⟩] (ipData t) ∧
    ScanState s (ipData t) a off wire rows ∧ FieldFrame s off wire t.mem (ipData t).mem ∧
    (ipData t).mem = ipWrite s t.mem off value := by
  have first := run_load_dword a t .rcx .r8 3 r.regs.live (by
    rw [args.payload]; exact r.bytes.grant _ _ fit)
  have output : t.regs.get .r12 = outputBase s := r.regs.output
  have last := run_store_ipv4 a _ .rcx 80 5 first.live (by
    change DataPermitted a ⟨true, t.regs.get .r12 + 80, 4⟩
    rw [output]; exact o.write 80 4 (by decide))
  have mem : (ipData t).mem = ipWrite s t.mem off value := by
    simp (config := {decide := true}) only [ipData, storeIPv4, ipWrite, loadDword, Regs.get_set_same, Regs.get_set_ne,
      output, args.payload, putField, Value.writeView, Value.trunc]
    rw [BitVec.and_assoc, BitVec.and_self]
  have c : ChangesOnly t.mem (ipData t).mem (outputBase s + BitVec.ofNat 64 80) 4 := by
    rw [mem]; exact putField_only t.mem (outputBase s) 80 (t.mem.readSize .d (keyAddress s off value))
  have f := c.optional h o (by decide) (by decide)
  exact ⟨first.append last, f.scan (u := ipData t) r ⟨r.regs.live, r.regs.forward, r.regs.stack,
    r.regs.input, r.regs.scratch, r.regs.output⟩ rfl rfl, f, mem⟩

theorem ScanState.ip_finish (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (pc : t.rip = base + 632#64) (image : loaded (chunks layout) base t)
    (args : Dispatch base s t off key value) (fit : value.offset + 4 ≤ wire.size) :
    LinkedReplay (family base layout) a t (parentTrace Block.at632.ops t) (ipFinish t) ∧
    ScanState s (ipFinish t) a off wire rows ∧ FieldFrame s off wire t.mem (ipFinish t).mem ∧
    (ipFinish t).rip = base + 886#64 ∧
    (ipFinish t).mem = flagWrite s (ipWrite s t.mem off value) 1 := by
  obtain ⟨first, ready, f, put⟩ := r.ip_data h o args fit
  obtain ⟨second, state, g, mem⟩ := ready.optional h o 1
  have done : (ipFinish t).rip = base + 886#64 := by
    simp only [ipFinish, jumpTo, markOptional, setFlag, ipData, storeIPv4, loadDword, pc, BitVec.add_assoc]; rfl
  have jump := run_jump a _ 235 5 second.live (by
    change canonical (ipFinish t).rip = true
    rw [done]; exact (h.code.code 886 (by rw [size_eq]; decide)).1)
  have both : Run a t Block.at632.ops (ipFinish t) := first.append (second.append jump)
  rw [put] at mem
  exact ⟨both.replay (b := .at632) pc image h.code, ⟨⟨⟨state.regs.live, state.regs.forward, state.regs.stack, state.regs.input, state.regs.scratch, state.regs.output⟩,
    ⟨state.frame.live, state.frame.stack, state.frame.link, state.frame.saved⟩, state.table, state.root, state.count⟩,
    state.payload, state.bytes, state.signature, state.seq⟩, f.trans g, done, mem⟩

end Discv5.ENRDecode.X86_64
