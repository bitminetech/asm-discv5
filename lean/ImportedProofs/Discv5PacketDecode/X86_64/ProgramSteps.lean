import ImportedProofs.Discv5PacketDecode.X86_64.Placement

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ScalarForm)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses localAccesses)
open Crypto.Poly1305.X86_64 (Readable Writable)

def decoderScalar : (op : Op) → Option { form : ScalarForm // op = form.op }
  | .mov sz dst src => some ⟨.mov sz dst src, rfl⟩
  | .bin kind sz dst src => some ⟨.bin kind sz dst src, rfl⟩
  | .lea sz dst src => some ⟨.lea sz dst src, rfl⟩
  | .movx .zero sz .b dst src => some ⟨.zeroExtendByte sz dst src, rfl⟩
  | .push .q (.reg src false) => some ⟨.push src, rfl⟩
  | .pop .q (.reg dst false) => some ⟨.pop dst, rfl⟩
  | .shift .shl sz dst (.imm8 count) => some ⟨.shl sz dst count, rfl⟩
  | .jcc flag disp => some ⟨.branch flag disp, rfl⟩
  | .jmp (.rel disp) => some ⟨.jump disp, rfl⟩
  | .ret => some ⟨.ret, rfl⟩
  | _ => none

def legalDecoderOp (i : Instr) : Bool :=
  if i = wordLoad ∨ i = ⟨.cmov .a .q .rcx (.reg .rax), 4⟩ then true
  else if let ⟨.call (.rel _), 5⟩ := i then true
  else (decoderScalar i.op).isSome

theorem legalDecoderOp_form {i : Instr} (known : legalDecoderOp i = true) : DecoderForm i := by
  unfold legalDecoderOp at known
  split at known
  · rename_i special
    exact special.elim DecoderForm.word DecoderForm.select
  · split at known
    · exact .branchLink _ rfl
    · obtain ⟨form, _⟩ := Option.isSome_iff_exists.mp known
      exact .scalar ⟨form.val, form.property⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem static_ops_legal :
    offsets.all (fun off => (decode archiveTemplate off).any legalDecoderOp) = true := by
  decide +kernel

theorem Entry.op_access {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    {offset : Nat} {op : Instr} (pc : s.rip = p.wrapper + BitVec.ofNat 64 offset)
    (fit : offset + op.len ≤ extent) (data : List DataAccess)
    (reads : ∀ access ∈ data, access.write = false → ∀ x, Crypto.X86_64.DataByte access x →
      (p.scope initial packet.size).protected x)
    (writes : ∀ access ∈ data, access.write = true → ∀ x, Crypto.X86_64.DataByte access x →
      (p.scope initial packet.size).exclusive x) :
    PermittedAccesses a s op data := by
  constructor
  · rintro x ⟨i, inside, rfl⟩
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    change i < op.len at inside
    exact entry.code_at (by omega)
  · intro access present x hits
    by_cases write : access.write = true
    · simpa only [write, if_true] using entry.write x (writes access present write x hits)
    · have read : access.write = false := Bool.eq_false_iff.mpr write
      simpa only [read, Bool.false_eq_true, if_false] using entry.read x (reads access present read x hits)

theorem Entry.replay_at {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    {offset : Nat} {op : Instr} (pc : s.rip = p.wrapper + BitVec.ofNat 64 offset)
    (site : offset ∈ offsets) (notCall : offset ∉ calls) (fit : offset + op.len ≤ extent)
    (decoded : decode archiveTemplate offset = some op) (live : s.ms = none)
    (images : Images p s) {data : List DataAccess} (seen : localAccesses s op = some data)
    (reads : ∀ access ∈ data, access.write = false → ∀ x, Crypto.X86_64.DataByte access x →
      (p.scope initial packet.size).protected x)
    (writes : ∀ access ∈ data, access.write = true → ∀ x, Crypto.X86_64.DataByte access x →
      (p.scope initial packet.size).exclusive x) :
    Replay p.wrapper p.calls a s [(s.rip, op, data)] (X86.step op s) := by
  have known := List.all_eq_true.mp static_ops_legal _ site
  simp only [decoded, Option.any_some] at known
  have linked : decode (decodedBytes p.calls offset) offset = some op := by
    simpa only [decodedBytes, if_neg notCall] using decoded
  exact .step live (fetch_loaded pc site linked fit images.wrapper) (legalDecoderOp_form known) seen
    (entry.op_access pc fit data reads writes) (.nil _)

end Discv5.PacketDecode.X86_64
