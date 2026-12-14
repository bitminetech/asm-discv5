import ImportedProofs.Discv5ENRDecode.X86ParseImage
import ImportedProofs.Discv5RLPDecode.X86ABI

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

open Discv5.RLPDecode (Invocation)
open Rlp.Baseline (Entry)
open Crypto.Baseline (Preserves)

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t : Cpu} {extent off : Nat}
  {wire : ByteArray} {events : List Discv5.Zero.X86_64.Observation}

private theorem entry_of_parts (encoded items : Crypto.Baseline.Region) (offset : Nat)
    (bytes : ByteArray) (p : Rlp.Baseline.Placement) (auth : Authority) (c : Cpu)
    (data : (Rlp.Layout.Call.decode encoded items offset bytes).valid c.mem.read)
    (grants : p.valid (.decode encoded items offset bytes) auth) (stack : p.stack.bytes = 56)
    (native : Rlp.X86_64.EntryState (.decode encoded items offset bytes) p c) :
    Entry Discv5.RLPDecode.X86.target .decode (.decode encoded items offset bytes) p auth c :=
  ⟨rfl, data, grants, stack, native⟩

theorem ParseMapping.entry (h : ParseMapping base layout a s extent off wire)
    (run : Cleared base layout a s t events) (len : 0 < wire.size ∧ wire.size ≤ 300) :
    Entry Discv5.RLPDecode.X86.target .decode (parseInvocation s extent off wire len).call
      (parsePlace base layout s) a (parseCall base layout t) := by
  refine entry_of_parts ⟨s.regs.get .rdi, extent⟩ (tableRegion s) off wire
    (parsePlace base layout s) a (parseCall base layout t) (h.valid run) h.placement rfl ?_
  let c := parseCall base layout t
  have r := run.length_registers
  have sp : c.regs.get .rsp = callSlot s := r.slot
  have dst : c.regs.get .rsi = itemsPtr s := by
    change (lengthState t).regs.get .rbp + 480#64 = _
    rw [r.scratch, itemsPtr]
  have src : c.regs.get .rdi = s.regs.get .rdi := r.input
  change Rlp.X86_64.EntryState (parseRequest s extent off wire) (parsePlace base layout s) c
  refine ⟨by change 1394 ≤ 1394; exact Nat.le_refl _, h.image_loaded run, ?_, r.live, r.forward,
    ?_, ?_, ?_, sp.symm, rfl, parse_link base layout t, ?_, h.canonicalAccess⟩
  · change parseBase base layout = parseBase base layout + 0#64
    exact (BitVec.add_zero _).symm
  · change [c.regs.get .rdi, c.regs.get .rsi] = [s.regs.get .rdi, itemsPtr s]
    rw [src, dst]
  · rw [sp, callSlot, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide), Nat.add_mod, h.alignment]
    decide
  · rw [sp, callSlot]
    change (s.regs.get .rsp - 112#64).toNat + 8 = (s.regs.get .rsp - 160#64).toNat + 56
    have room := h.stackRoom
    have lo : 112#64 ≤ s.regs.get .rsp := by rw [BitVec.le_def]; change 112 ≤ _; omega
    have hi : 160#64 ≤ s.regs.get .rsp := BitVec.le_def.mpr (by exact room)
    rw [BitVec.toNat_sub_of_le lo, BitVec.toNat_sub_of_le hi]
    change (s.regs.get .rsp).toNat - 112 + 8 = (s.regs.get .rsp).toNat - 160 + 56
    omega
  · exact (h.code.code 109 (by rw [size_eq]; decide)).1

theorem ParseMapping.execute (h : ParseMapping base layout a s extent off wire)
    (run : Cleared base layout a s t events) (len : 0 < wire.size ∧ wire.size ≤ 300)
    {peer : Nat → Crypto.Baseline.Memory → Crypto.Baseline.Memory}
    (keep : Preserves ((parsePlace base layout s).footprint (parseRequest s extent off wire)) peer) :
    let i := parseInvocation s extent off wire len
    let p := parsePlace base layout s
    let initial := parseCall base layout t
    let target := Discv5.RLPDecode.X86.target
    LinkedReplay (family base layout) a t (parseTrace layout t) initial ∧
    Entry target .decode i.call p a initial ∧
    ∃ final trace,
      target.run p a peer (2048 * (1 + wire.size)) initial = some (final, trace) ∧
      target.returned p initial final ∧ i.resultAt (target.memory final) (target.status final) ∧
      trace.length ≤ 2048 * (1 + wire.size) ∧ Rlp.Baseline.SafeTrace i.call p a [] trace ∧
      target.callsAndEffects .decode initial trace ∧ target.timing initial trace ∧
      target.disclosures i.call initial final trace ∧
      (∀ addr, i.encoded.Contains addr → target.memory final addr = target.memory initial addr) ∧
      (∀ addr, p.code.Contains addr → target.memory final addr = target.memory initial addr) := by
  have entry := h.entry run len
  exact ⟨h.toParseRights.to_parse run len, entry, Discv5.RLPDecode.X86.equal.execution
    (parseInvocation s extent off wire len) _ _ _ peer entry keep⟩

end Discv5.ENRDecode.X86_64
