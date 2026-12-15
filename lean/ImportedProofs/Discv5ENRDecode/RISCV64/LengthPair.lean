import ImportedProofs.Discv5ENRDecode.RISCV64.ParsePair

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Reference (ByteList)
open Rlp.Reference (Record)
open EthLib.Networking.Enr (Enr)
open Discv5.IDVerify.RISCV64 (peerWindow peerWindow_length peerWindow_append)
variable {s t u v a : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Record}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start mid out : RegisterMachine}
  {env : Nat → Option (PeerWrite layout ram)} {tick : Nat} {record : Enr} {key : ByteArray}
  {groups : List (List Access)} {d : Decision} {n : Nat}

open AES128GHASH.RV64 (octets)
open Discv5.Imported.Secp256k1Decompress.RISCV64 (stepBound)
open Discv5.Imported.Secp256k1Verify.RISCV64 (acceptedBound)

variable {x y : Lane linked input size} {i j k b : Nat} {l r : RegisterMachine} {tr tr' : Trace}
  {a' u' t' v' : CPU} {initial initial' : Memory}

theorem Exit.frozen {status : Addr} (h : Exit s u status) (b : Buffers s input size) : Frozen s u :=
  fun a away => h.writes a (fun k => away (b.output.writes _ k)) (fun k => away (b.stack.writes _ k))

theorem Lane.short (view : VirtualState x.layout x.start x.s) (small : size < 10240) (i : Nat) :
    x.Finish i x.start (localTrace 37 (smallEvents linked x.s)) := by
  obtain ⟨o, z, path, live, e, kept⟩ := early_capacity x.buffers x.guard small x.platform view
    (peerWindow_length x.env i 37)
  exact ⟨o, z, .single path, live, e.returned, e.stack, e.kept, e.code, e.frozen x.buffers,
    fun _ => kept, by simp [capacity_reference small]⟩

theorem Lane.badLength (enough : 10240 ≤ size) (bad : ¬(0 < input.bytes.size ∧ input.bytes.size ≤ 300))
    (apart : (imageRegion linked).Disjoint (outputBuffer x.s)) (call : AtZero linked x.s t)
    (here : x.Here m (cleared t)) (i : Nat) :
    x.Finish i m (localTrace (lengthTicks input.bytes.size + 16)
      (rejectEvents linked (cleared t) input.bytes.size)) := by
  obtain ⟨o, z, path, live, e, _⟩ := early_length x.buffers enough bad call apart x.platform here
    (peerWindow_length x.env i _)
  exact ⟨o, z, .single path, live, e.returned, e.stack, e.kept, e.code, e.frozen x.buffers,
    by simp [length_reference enough bad], by simp [length_reference enough bad]⟩

structure ClearedPair (t t' : CPU) : Prop where
  pc : (cleared t).pc = (cleared t').pc
  sp : (cleared t).reg 2 = (cleared t').reg 2
  record : (cleared t).reg 9 = (cleared t').reg 9
  scratch : (cleared t).reg 18 = (cleared t').reg 18
  size : lengthWord (cleared t) = lengthWord (cleared t')

theorem cleared_same (regs : x.s.regs = y.s.regs) (call : AtZero linked x.s t)
    (call' : AtZero linked y.s t') : ClearedPair t t' := by
  refine ⟨call.link.trans call'.link.symm, ?_, ?_, ?_, ?_⟩
  · rw [cleared_reg t 2 (by decide) (by decide), cleared_reg t' 2 (by decide) (by decide),
      call.sp, call'.sp]; simp only [frameBase, CPU.reg, regs]
  · rw [cleared_reg t 9 (by decide) (by decide), cleared_reg t' 9 (by decide) (by decide),
      call.record, call'.record]; simp only [CPU.reg, regs]
  · rw [cleared_reg t 18 (by decide) (by decide), cleared_reg t' 18 (by decide) (by decide),
      call.scratch, call'.scratch]; simp only [CPU.reg, regs]
  · exact BitVec.eq_of_toNat_eq ((length_value x.buffers call).trans (length_value y.buffers call').symm)

def prepareTrace (linked : LinkedImage) (t : CPU) (n : Nat) :=
  localTrace (lengthTicks n + 8) (lengthEvents linked (cleared t) n ++
    parserEvents linked (afterLength linked (cleared t) n))

theorem prepare_same (c : ClearedPair t t')
    (p : LengthPath linked (cleared t) n (afterLength linked (cleared t) n))
    (q : LengthPath linked (cleared t') n (afterLength linked (cleared t') n)) :
    prepareTrace linked t n = prepareTrace linked t' n := by
  unfold prepareTrace parserEvents
  rw [length_trace linked n c.pc c.record c.size, table_trace linked
    (p.pc.trans q.pc.symm) (p.record.trans (c.record.trans q.record.symm))
    (p.scratch.trans (c.scratch.trans q.scratch.symm))]

theorem Lane.prepare (enough : 10240 ≤ size) (ok : 0 < input.bytes.size ∧ input.bytes.size ≤ 300)
    (call : AtZero linked x.s (zeroStart linked x.s))
    (here : x.Here m (cleared (zeroStart linked x.s)))
    (p : LengthPath linked (cleared (zeroStart linked x.s)) input.bytes.size
      (afterLength linked (cleared (zeroStart linked x.s)) input.bytes.size)) (i : Nat) :
    ∃ o u, x.Path i m (prepareTrace linked (zeroStart linked x.s) input.bytes.size) o ∧
      x.Here o u ∧ ParserArgs linked x.s input u ∧ Resident linked u := by
  have q := parse_grant x.buffers call enough ok p
  obtain ⟨o, path, live⟩ := (p.path.thenRun q.path).scheduled x.platform here (peerWindow_length x.env i _)
  exact ⟨o, _, .single path, live, parse_args x.buffers call p q, q.image⟩

end Discv5.ENRDecode.RISCV64
