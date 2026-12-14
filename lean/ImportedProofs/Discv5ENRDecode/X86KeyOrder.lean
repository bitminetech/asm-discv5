import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86OrderStart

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
open Portable (wireRowBytes)
open EthLib.Networking.Enr (keyLt)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

theorem ScanState.order (r : ScanState s t a off wire rows)
    (g : TableRights s a) (pc : t.rip = base + 346#64)
    (image : loaded (chunks layout) base t) (code : CodeAuthority (chunks layout) base a)
    {prev key : Record} (before : PreviousKey s t.mem off wire prev)
    (ptr : t.regs.get .rdi = localRead s t.mem 8)
    (args : KeyArguments s t off key) (fit : key.offset + key.length ≤ wire.size)
    (len : wire.size ≤ 300) :
    ∃ seen u, Limited 4220 (family base layout) a t seen u ∧
      seen = blockEvents base .at346 {rsp := localBase s} ++
        orderEvents base (keyAddress s off prev) (keyAddress s off key) (rowBytes wire prev) (rowBytes wire key) 0 ∧
      ScanState s u a off wire rows ∧
      u.mem = t.mem ∧ u.regs.get .r15 = t.regs.get .r15 ∧ KeyArguments s u off key ∧
      u.rip = if keyLt (wireRowBytes wire prev) (wireRowBytes wire key)
        then base + 402#64 else base + 1158#64 := by
  obtain ⟨start, state, here, width⟩ := r.order_start g pc image code
  have inputs : OrderInputs a (orderStart t) (rowBytes wire prev) (rowBytes wire key) := by
    have src : (orderStart t).regs.get .rdi = keyAddress s off prev := ptr.trans before.ptr
    have dst : (orderStart t).regs.get .rsi = keyAddress s off key := args.ptr
    have count : (orderStart t).regs.get .rdx = BitVec.ofNat 64 key.length := args.width
    have bound := before.fit
    constructor
    · rw [src]; exact state.bytes.keyBytes before.fit
    · rw [dst]; exact state.bytes.keyBytes fit
    · rw [width, before.width, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp [rowBytes]
    · rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp [rowBytes]
  obtain ⟨_, u, ⟨steps, cost⟩, loopObs, frame, result⟩ := inputs.loop state.regs.live here 0 (Nat.zero_le _) rfl
    (start.keeps_code ⟨code.code, code.separate⟩ image) code
  have size := before.fit
  simp only [rowBytes, List.length_map, List.length_range] at cost
  refine ⟨_, u, ⟨start.append steps, by count_steps⟩, ?_, frame.scan state, frame.mem, frame.index,
    ⟨frame.key.trans args.ptr, frame.width.trans args.width⟩, ?_⟩
  · have first : parentTrace Block.at346.ops t = blockEvents base .at346 {rsp := localBase s} :=
      trace346 r.regs.live rfl pc r.regs.stack
    have src : (orderStart t).regs.get .rdi = keyAddress s off prev := ptr.trans before.ptr
    have dst : (orderStart t).regs.get .rsi = keyAddress s off key := args.ptr
    rw [first, loopObs, src, dst]
  simpa only [List.drop_zero, row_bytes before.fit, row_bytes fit, keyLt] using result

end Discv5.ENRDecode.X86_64
