import ImportedProofs.Discv5HandleMessage.ARM64ReadField

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 420000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}

open Crypto.Baseline (Authority)
open Rlp.Baseline (Event SafeTrace)
open OnPong.ARM64 (Returned)
variable {m : Arm64.Memory} {pl : Rlp.Baseline.Placement} {auth : Authority} {d : SendMessage.Input}
  {size : RLPDecode.Site.admits .message body}

open Rlp.Reference (itemAt)

theorem image_preserved {m n : Memory} (entry : SaveEntry initial)
    (before : ImageLoaded initial.pc m)
    (exec : ∀ i, n.canExec (sitePC initial.pc i) 4 = true)
    (same : ∀ q, (callerCode initial).Contains q → n.read8 q = m.read8 q) :
    ImageLoaded initial.pc n := by
  intro i
  obtain ⟨align,_,encoded⟩ := before i
  refine ⟨align,exec i,?_⟩
  have bytes : ∀ j < 4, n.read8 (sitePC initial.pc i + BitVec.ofNat 64 j) =
      m.read8 (sitePC initial.pc i + BitVec.ofNat 64 j) := by
    intro j hj
    refine same (sitePC initial.pc i + BitVec.ofNat 64 j) ?_
    have fit : 4 * i.val + j < (callerCode initial).size := by
      change 4 * i.val + j < 356
      have := i.isLt
      omega
    have hit := Bucket.ARM64.offset_in entry.callerCodeValid fit
    change (callerCode initial).Contains (initial.pc + BitVec.ofNat 64 (4 * i.val + j)) at hit
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at hit
  have word : n.read32 (sitePC initial.pc i) = m.read32 (sitePC initial.pc i) := by
    unfold Memory.read32
    rw [bytes 0 (by decide),bytes 1 (by decide),bytes 2 (by decide),bytes 3 (by decide)]
  rwa [word]

theorem read_root (v : l.Valid d) (held : Tagged l tag s)
    (data : Prepared l m body (decodeCall initial.pc pl (enterState initial.pc l s)).mem.read8)
    (input : Rlp.Baseline.Entry Rlp.ARM64.target .decode (decoder l body size).call pl auth (decodeCall initial.pc pl (enterState initial.pc l s)))
    (separate : ∀ q, ProtectedByte l q → ¬pl.stack.Contains q)
    (entry : SaveEntry initial)
    (before : ImageLoaded initial.pc (decodeCall initial.pc pl (enterState initial.pc l s)).mem)
    (free : ∀ q, (callerCode initial).Contains q → ¬pl.stack.Contains q ∧ ¬(OnPong.itemsArea l).Contains q)
    (permissions : ∀ t events, Rlp.ARM64.target.run pl auth (fun _ bytes => bytes)
        (2048 * (1 + body.size)) (decodeCall initial.pc pl (enterState initial.pc l s)) = some (t,events) →
      (∀ i, t.mem.canExec (sitePC initial.pc i) 4 = true) ∧
      t.mem.canRead (OnPong.header l + 8#64) 8 = true ∧ t.mem.canRead (row l 0) 8 = true) :
    let call := decodeCall initial.pc pl (enterState initial.pc l s)
    ∃ t events, Rlp.ARM64.target.run pl auth (fun _ bytes => bytes)
        (2048 * (1 + body.size)) call = some (t,events) ∧
      Returned call t ∧ events.length ≤ 2048 * (1 + body.size) ∧
      SafeTrace (decoder l body size).call pl auth [] events ∧
      Rlp.ARM64.target.callsAndEffects .decode call events ∧
      Rlp.ARM64.target.timing call events ∧
      Rlp.ARM64.target.disclosures (decoder l body size).call call t events ∧
      Envelope l t.mem body tag (t.readReg64 .x0).toNat (inspect tag body) ∧
      Retained l call.mem t.mem ∧
      (∀ q, ¬pl.stack.Contains q → ¬(OnPong.itemsArea l).Contains q →
        t.mem.read8 q = call.mem.read8 q) ∧
      ∃ z xs, Replay initial.pc (continuation initial) t xs z ∧ xs.length ≤ 10 ∧
        z.mem = t.mem ∧ Carried s z ∧ Tagged l tag z ∧ Retained l call.mem z.mem ∧
        ((Cursor initial 82 z ∧
        ((inspect tag body = .malformed ∧ xs = decodeFailedTrace initial.pc) ∨
         (inspect tag body = .nonList ∧ xs = decodeFailedTrace initial.pc ++ rootTrace initial.pc l))) ∨
       (Cursor initial 42 z ∧ z.readReg64 (.gpr 28) = l.scratch.base ∧
          xs = decodeFailedTrace initial.pc ++ rootTrace initial.pc l ∧
          ∃ rs fields, RLPDecode.reference .message body = .ok rs ∧
            Table l z.mem rs body ∧ itemAt rs body 0 = .list fields ∧
            FieldPath l z.mem body tag fields (inspect tag body))) := by
  let call := decodeCall initial.pc pl (enterState initial.pc l s)
  obtain ⟨t,events,path,ret,bound,safe,effects,timing,disclosure,result,keep⟩ :=
    decode_run v tag data input separate
  obtain ⟨pc,live,pre⟩ := decoder_carried ret
  have work := (pre.tagged held).work
  have bytes : (∀ q, ¬pl.stack.Contains q → ¬(OnPong.itemsArea l).Contains q →
        t.mem.read8 q = call.mem.read8 q) := parser_frame input path
  obtain ⟨exec,off,word⟩ := permissions t events path
  have image : ImageLoaded initial.pc t.mem :=
    image_preserved entry before exec (fun q h => bytes q (free q h).1 (free q h).2)
  have here : Cursor initial 34 t := ⟨pc,live,image⟩
  obtain ⟨z,xs,steps,limit,eq,branch,decision⟩ :=
    decide_root entry here work rfl result off word
  have carried := pre.trans (root_carried branch)
  have stable : Retained l call.mem z.mem := by
    rw [eq]
    exact keep
  exact ⟨t,events,path,ret,bound,safe,effects,timing,disclosure,result,keep,bytes,
    z,xs,steps,limit,eq,carried,carried.tagged held,stable,decision⟩

end Discv5.HandleMessage.ARM64
