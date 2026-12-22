//! roxmltree = "=0.21.3"
fn main() {
    let t = "<?xml version='1.0'?><!DOCTYPE r [<!ENTITY e 'ent &#65;'>]><r xmlns='urn:d' xmlns:p='urn:p'>\n <a id='1' p:k='&lt;v&gt;'>x&e;<![CDATA[<c>]]></a><!-- c --><p:b/><?pi v?>tail</r>"; let d = roxmltree::Document::parse_with_options(t, roxmltree::ParsingOptions { allow_dtd: true, ..Default::default() }).unwrap();
    for n in d.descendants() { println!("{:?} {:?} {:?} {:?} {:?} {:?}", n.node_type(), n.tag_name(), n.text(), n.range(), d.text_pos_at(n.range().start), n.attributes().map(|a| (a.namespace(), a.name(), a.value())).collect::<Vec<_>>()); }
    let r = d.root_element(); println!("{:?} {:?} {:?}", r.first_element_child().map(|n| n.next_sibling_element().map(|n| n.tag_name().name())), r.lookup_prefix("urn:p"), r.children().count()); for b in ["", "<a>", "<a></b>", "<a b='1' b='2'/>", "<a>&x;</a>", "<p:a/>", "<a/><b/>", "<a \u{1}/>"] { println!("{}", roxmltree::Document::parse(b).map(|_| ()).unwrap_err()); }
}
