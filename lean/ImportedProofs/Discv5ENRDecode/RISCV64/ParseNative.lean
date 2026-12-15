import ImportedProofs.Discv5ENRDecode.RISCV64.ParseInput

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
open Discv5.RLPDecode (Invocation)
open Discv5.RLPDecode.RISCV64User (Input BatchLocalPath fullEvent rlp_decode_equal)
open Rlp.RISCV64 (decodePublicEvents calleeSaved)
open Rlp.Baseline (Event Placement SafeTrace)

variable {layout : TranslatedMemory} {ram : Addr → Prop} {m start out : RegisterMachine}
  {s t u : CPU} {linked : LinkedImage} {size : Nat} {input : ByteList}

theorem Live.platform (here : Live layout ram start s m t)
    (base : DecoderPlatform layout ram start s) : PeerPlatform layout ram m t := by
  refine ⟨fun q h => base.native q (here.system.trans h), base.ownsOrdinary, ?_⟩
  intro q v sys perms frame view
  exact base.ram q v (here.system.trans sys) (fun a => (here.perms a).trans (perms a))
    (here.frame.trans frame) view

theorem parser_permissions {history asts trace}
    (steps : BatchLocalPath layout ram m t history asts trace out u) : SamePermission t u := by
  induction steps with
  | nil => intro; rfl
  | @cons _ _ _ s _ op _ _ _ _ _ _ _ _ _ _ ih =>
    exact fun a => (op.permissions s a).symm.trans (ih a)

def parseTrace (linked : LinkedImage) (s : CPU) (input : ByteList) : List Event :=
  (decodePublicEvents (parserAddress linked) (inputBuffer s input) (tableRegion s)
    input.offset input.bytes).map (fullEvent (parserAddress linked) (frameBase s))

def batches (peers : List (Option (PeerWrite layout ram))) := peers.map Option.toList

structure ParseRun (layout : TranslatedMemory) (ram : Addr → Prop) (linked : LinkedImage)
    (s : CPU) (input : ByteList) (ok : 0 < input.bytes.size ∧ input.bytes.size ≤ 300)
    (m : RegisterMachine) (t : CPU) (peers : List (Option (PeerWrite layout ram)))
    (out : RegisterMachine) (u : CPU) : Prop where
  entry : Input (parseRequest s input ok) (parsePlace linked s) (parseAuth linked s input) t
  start : VirtualState layout m t
  budget : (parseTrace linked s input).length ≤ 2048 * (1 + input.bytes.size)
  safe : SafeTrace (parseRequest s input ok).call (parsePlace linked s) (parseAuth linked s input) []
    (parseTrace linked s input)
  stack : ∀ event ∈ parseTrace linked s input, event.sp = frameBase s
  native : ∃ asts, BatchLocalPath layout ram m t (batches peers) asts (parseTrace linked s input) out u ∧
    asts.length = (parseTrace linked s input).length
  result : (parseRequest s input ok).resultAt (fun q => (out.mem[(layout.backing q).toNat]?).getD 0)
    ((readGpr out 10#5).getD 0).toNat
  frame : (∀ peer ∈ batches peers, peer = []) → RAMFrame layout.owned m out
  pc : u.pc = linkedAddress linked + 102#64
  kept : ∀ r ∈ 1#5 :: calleeSaved, u.reg r = t.reg r
  edits : u.mem = Rlp.ARM64.applyDecodeWrites (tableRegion s).base t.mem
    (Rlp.RISCV64.decodeBodyWrites input.bytes (tableRegion s))
  preserved : ∀ a, ¬(tableRegion s).Contains a → u.mem.read8 a = t.mem.read8 a
  header : ∀ a, (Crypto.Baseline.Region.mk (tableRegion s).base 8).Contains a → u.mem.read8 a = t.mem.read8 a

theorem parse_native {ok : 0 < input.bytes.size ∧ input.bytes.size ≤ 300}
    (entry : Input (parseRequest s input ok) (parsePlace linked s) (parseAuth linked s input) t)
    (live : Live layout ram start s m t) (platform : DecoderPlatform layout ram start s)
    (observed : ∀ a, (parsePlace linked s).footprint (parseRequest s input ok).call a → layout.observed a)
    (peers : List (Option (PeerWrite layout ram)))
    (ticks : peers.length = (parseTrace linked s input).length) :
    ∃ out u, ParseRun layout ram linked s input ok m t peers out u ∧ Live layout ram start s out u := by
  obtain ⟨events, shape, budget, safe, stack, run⟩ :=
    rlp_decode_equal entry live.view (live.platform platform) observed
  change events = parseTrace linked s input at shape
  subst events
  obtain ⟨out, asts, u, path, count, view, sys, effects, frame, own, pc, kept, result, edits, saved, header, _⟩ :=
    run (batches peers) (by rw [batches, List.length_map, ticks])
  have permissions := parser_permissions path
  refine ⟨out, u, ⟨entry, live.view, budget, safe, stack, ⟨asts, path, count⟩, result, own, ?_, ?_,
    edits, saved, header⟩, view, live.system.trans sys, live.frame.trans frame, live.effects.trans effects,
    (fun a => (live.perms a).trans (permissions a)), live.fixed.trans ?_⟩
  · exact Option.some.inj (view.regs.pc.symm.trans pc)
  · intro r hr
    exact Option.some.inj ((view.regs.gprs r).symm.trans ((kept r hr).trans (live.view.regs.gprs r)))
  · intro r h
    have hr : r ∈ 1#5 :: calleeSaved := by rcases h with rfl | rfl <;> decide
    exact Option.some.inj ((view.regs.gprs r).symm.trans ((kept r hr).trans (live.view.regs.gprs r)))

end Discv5.ENRDecode.RISCV64
